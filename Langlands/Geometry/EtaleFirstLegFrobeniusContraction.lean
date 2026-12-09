import WeilConjectures.TraceFormula.LocalTermLocality

/-! # Contraction for a Frobenius twist with étale exceptional leg -/

noncomputable section

open CategoryTheory CategoryTheory.Limits
open scoped CategoryTheory.Functor CategoryTheory.Obj

namespace AlgebraicGeometry.ProEtale.CondensedRing

open Scheme

universe u

set_option autoImplicit false

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  {K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧}

namespace Correspondence

variable (c : Correspondence ℓ K)

/-- An open subscheme of the support, with its induced structure map to the base point. -/
abbrev supportOpen (W : c.C.left.Opens) : Over (Spec (.of k)) :=
  Over.mk (W.ι ≫ c.C.hom)

/-- The open immersion of a support open into the support of the correspondence. -/
abbrev supportOpenInclusion (W : c.C.left.Opens) : c.supportOpen W ⟶ c.C :=
  Over.homMk W.ι

/-- Restrict to an open in the support, as in Varshavsky §1.1.9. The base and
coefficient object are fixed, and `j^* u` is transported along composition and `j^! ≅ j^*`. -/
def restrictSupport (W : c.C.left.Opens) : Correspondence ℓ K := by
  haveI : IsLocallyNoetherian c.C.left := LocallyOfFiniteType.isLocallyNoetherian c.C.hom
  haveI : CompactSpace c.C.left := QuasiCompact.compactSpace_of_compactSpace c.C.hom
  haveI : IsNoetherian c.C.left := ⟨⟩
  let j := c.supportOpenInclusion W
  haveI : IsOpenImmersion j.left := inferInstanceAs (IsOpenImmersion W.ι)
  haveI : LocallyOfFiniteType (c.supportOpen W).hom :=
    inferInstanceAs (LocallyOfFiniteType (W.ι ≫ c.C.hom))
  haveI : QuasiCompact (c.supportOpen W).hom :=
    inferInstanceAs (QuasiCompact (W.ι ≫ c.C.hom))
  haveI : IsSeparated (c.supportOpen W).hom :=
    inferInstanceAs (IsSeparated (W.ι ≫ c.C.hom))
  exact
    { C := c.supportOpen W
      c₁ := j ≫ c.c₁
      c₂ := j ≫ c.c₂
      u := (boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ j c.c₂).hom.app K ≫
        (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ j).map c.u ≫
        (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app _ ≫
        (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j c.c₁).inv.app K }

/-- Rational points where the two legs of the correspondence agree. -/
abbrev FixedRationalPoints : Type u :=
  {y : RationalPoint c.C // y ≫ c.c₁ = y ≫ c.c₂}

end Correspondence

/-- A positive model Frobenius twist on the ordinary leg of a correspondence
with étale exceptional leg has finitely many fixed rational points. At each one
there is a contracting support restriction. The corresponding reduced point is
open and closed in either fixed locus and its local term is preserved. -/
def EtaleFirstLegFrobeniusContractingStatement : Prop :=
  ∀ (k₀ : Type u) [Field k₀] [Finite k₀] (k : Type u) [Field k] [Algebra k₀ k]
    [IsAlgClosure k₀ k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (X₀ : Scheme.{u}) (f₀ : X₀ ⟶ Spec (.of k₀)) (p : X.left ⟶ X₀)
    (Φ : X ⟶ X), IsModelFrobenius Φ f₀ p →
  ∀ (K : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    (c : Correspondence ℓ K) [Etale c.c₁.left] (d : c.C ⟶ X) (m : ℕ),
    1 ≤ m → c.c₂ = d ≫ frobeniusIterate Φ m →
    Finite c.FixedRationalPoints ∧
      ∀ y : c.FixedRationalPoints,
        ∃ (W : c.C.left.Opens) (z : RationalPoint (c.restrictSupport W).C),
          z ≫ c.supportOpenInclusion W = y.1 ∧
          ∃ hc : (c.restrictSupport W).IsContractingAt z,
            ∀ F : c.FixedLocus,
              ∃ hF : IsOpenImmersion (F.liftPoint y.1 y.2).left,
                ∀ G : (c.restrictSupport W).FixedLocus,
                  ∃ hG : IsOpenImmersion (G.liftPoint z hc.comp_c₁_eq_comp_c₂).left,
                    letI := hF
                    letI := hG
                    (c.traceClass F).localTerm (F.liftPoint y.1 y.2) =
                      ((c.restrictSupport W).traceClass G).localTerm
                        (G.liftPoint z hc.comp_c₁_eq_comp_c₂)

end AlgebraicGeometry.ProEtale.CondensedRing

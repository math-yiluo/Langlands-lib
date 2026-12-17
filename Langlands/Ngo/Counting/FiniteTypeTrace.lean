import Langlands.Ngo.Counting.Localization
import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.QuotientTrace

/-! # Character traces via localization for finite type schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor
open Langlands.GroupoidCardinality Langlands.ProfiniteCohomology

universe u

namespace CompactExtension

variable {ℓ : ℕ} [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]
  (D : CompactExtension ℓ k) (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  (a : SchemeAction G.toGrp X) (χ : geometricPoints k G →* (PadicAlgCl ℓ)ˣ)

/-- Simultaneous eigenspace for the pullbacks by translation. -/
def characterSpace (i : ℤ) : Submodule (PadicAlgCl ℓ) (D.H X i) :=
  ⨅ p : geometricPoints k G, Module.End.eigenspace (D.translation G a i p) (χ p : PadicAlgCl ℓ)

/-- Degreewise automorphisms on the character spaces. -/
abbrev CharacterOperators :=
  ∀ i : ℤ, D.characterSpace G a χ i ≃ₗ[PadicAlgCl ℓ] D.characterSpace G a χ i

/-- The automorphisms are restrictions of geometric Frobenius. -/
def IsCharacterFrobenius (F : D.CharacterOperators G a χ) : Prop :=
  ∀ i v, (F i v).val = D.F X i v.val

/-- Alternating trace of Frobenius powers when `F` is the restricted Frobenius. -/
def degreeCharacterTrace (F : D.CharacterOperators G a χ) (n : ℕ) : PadicAlgCl ℓ :=
  ∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _ ((F i).toLinearMap ^ n)

end CompactExtension

/-- Ngô 8.1.6 for an extension of compact supports satisfying equivariant localization,
both for all powers in the twist model and for rational quotient objects. -/
def FiniteTypeTraceStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (D : CompactExtension ℓ k), D.AgreesOnSeparated → D.HasLocalization →
    ∀ (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
      (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
      [a : SchemeAction G.toGrp X],
      letI := geometricAction k G a
      let c := componentProjection k G
      let σ := geometricFrobeniusOnPoints k G.toGrp
      let H := finiteTypeIdentityComponent G.toGrp
      (∃ hf : ∀ n : ℕ, 0 < n → IsFinite (DegreeTwists k G a n),
        ∀ (κ : componentGroup k G →* (PadicAlgCl ℓ)ˣ) (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
          ∃ F : D.CharacterOperators G a (κ.comp c),
            D.IsCharacterFrobenius G a (κ.comp c) F ∧
            ∀ (n : ℕ) (hn : 0 < n),
              degreeMass k G a (κ.comp c) hκ n (hf n hn) =
                D.degreeCharacterTrace G a (κ.comp c) F n) ∧
      (∃ (h : GroupoidCardinality.IsFinite (QuotientObject G.toGrp X))
        (hs : IsSmoothRep (pointModule k G)),
        letI := hs
        ∃ cl : Weight (QuotientObject G.toGrp X) (pointH1 k G),
          IsTorsorClass k G cl ∧
          ∀ κ : pointH1 k G →* (PadicAlgCl ℓ)ˣ,
            ∃ χ : componentGroup k G →* (PadicAlgCl ℓ)ˣ, IsComponentLift k G κ χ ∧
              ∃ F : D.CharacterOperators G a (χ.comp c),
                D.IsCharacterFrobenius G a (χ.comp c) F ∧
                (Nat.card (affinePoints H (CommAlgCat.of k k)) : PadicAlgCl ℓ) *
                  weightedCard h (torsorWeight k G cl κ) = D.degreeCharacterTrace G a (χ.comp c) F 1)

end Langlands.Ngo.Counting

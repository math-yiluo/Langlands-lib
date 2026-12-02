import Langlands.Correspondence.Laumon.CurveEndomorphismGraphPointLocalTerm
import Langlands.Correspondence.Laumon.SectionCoincidenceClass

/-!
# Local terms of curve endomorphisms through coincidence classes of sections

The graph `Γ_h` of an endomorphism `h` of a curve `C` and the diagonal `Δ_C` are two sections of
the first projection `C × C ⟶ C`, and the fixed locus of the graph correspondence of `h` is their
coincidence scheme. This module states two propositions and a reduction:

* `GraphSupportedClassSectionClassStatement`: for the graph correspondence `(X, 𝟙, h)` of the
  constant complex `ℚ̄_ℓ`, the mate of its coefficient map, read through external duality, is the
  class of the section `(𝟙, h)` of the first projection `X × X ⟶ X`, followed by an
  identification `Rp₁^! ℚ̄_ℓ ≅ ℚ̄_ℓ ⊠ D(ℚ̄_ℓ)` that does not depend on `h`;
* `SectionCoincidenceLocalTermProportionalStatement`: for a smooth relative curve `p : X ⟶ S`
  over a smooth curve `S` and a section `τ`, the local term at an isolated coincidence point over
  a fixed point `x` of `S` of the coincidence section of a second section `σ` with `τ` is the
  length of the local ring of the coincidence scheme there times a factor independent of `σ`
  (a relative form of SGA 5, Exposé III, (4.12.1));
* `CurveEndomorphismGraphPointLocalTermCoincidenceReductionStatement`: the two propositions
  imply `CurveEndomorphismGraphPointLocalTermProportionalStatement`.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

/-- **The supported class of a graph correspondence of `ℚ̄_ℓ` is the class of its support
section.** Let `X` be a separated scheme of finite type over `k`. There is an isomorphism
`ψ : Rp₁^! ℚ̄_ℓ ≅ ℚ̄_ℓ ⊠ D_X(ℚ̄_ℓ)` on `X × X`, `p₁` the first projection, such that for every
endomorphism `h` of `X`, with the graph correspondence `c = (X, 𝟙, h)` of the constant complex
`ℚ̄_ℓ` and its canonical coefficient map `Lh^* ℚ̄_ℓ ≅ ℚ̄_ℓ`, the mate of the coefficient map of `c`
read through external duality, `ℚ̄_ℓ,X ⟶ Rc^! (ℚ̄_ℓ ⊠ D_X ℚ̄_ℓ)`, is the class
`ℚ̄_ℓ,X ⟶ Rc^! Rp₁^! ℚ̄_ℓ,X` of the section `c = (𝟙, h)` of `p₁` (`sectionClass`) followed by
`Rc^! ψ`. -/
def GraphSupportedClassSectionClassStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    [QuasiCompact X.hom] [IsSeparated X.hom],
    ∃ ψ : (boundedConstructibleUpperShriek ℓ (prod.fst : X ⨯ X ⟶ X)).obj (𝟙_ _) ≅
        externalProduct ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))
          (verdierDual ℓ (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧))),
      ∀ h : X ⟶ X,
        let c := Correspondence.ofGraph (𝟙_ (Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧)) h
          (Functor.Monoidal.εIso
            (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ h)).inv
        c.mate ≫ c.verdierDualityIso.hom =
          sectionClass ℓ prod.fst c.support c.support_fst ≫
            (boundedConstructibleUpperShriek ℓ c.support).map ψ.hom

set_option synthInstance.maxHeartbeats 400000 in
/-- **Local terms of coincidence sections of sections of a smooth relative curve are
proportional to the multiplicities** (a relative form of SGA 5, Exposé III, (4.12.1)). Let `k` be
an algebraically closed field of characteristic `p ≠ ℓ`, `S` a separated smooth curve over `k`,
`p : X ⟶ S` a smooth morphism of relative dimension `1` from a separated scheme of finite type
over `k`, `τ` a section of `p`, `θ : Lτ^* Rp^! ℚ̄_ℓ,S ≅ ω_S` an isomorphism and `x` a point of
`S`. There is an endomorphism `c` of the unit of `Dᵇc(Spec k)⟦ℚ̄_ℓ⟧` such that for every section
`σ` of `p`, every cartesian square `i₁ ≫ σ = i₂ ≫ τ` with vertex `D` (the coincidence scheme of
`σ` and `τ`), every open and closed part `j : B ⟶ D` proper over `k` with a single point `b`, and
`i₁ (j b) = x`, the local term on `B` of the coincidence section of `σ` and `τ` read through `θ`
(`coincidenceSection`) is `length 𝒪_{B,b} • c`. The factor `c` may depend on `ℓ`, `k`, `S`, `X`,
`p`, `τ`, `θ` and `x`, not on `σ`. -/
def SectionCoincidenceLocalTermProportionalStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [IsAlgClosed k] [Fact (ringChar k).Prime]
    [Fact (ringChar k ≠ ℓ)] (S : Over (Spec (.of k))) [LocallyOfFiniteType S.hom]
    [SmoothOfRelativeDimension 1 S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
    (X : Over (Spec (.of k)))
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom] (p : X ⟶ S)
    [SmoothOfRelativeDimension 1 p.left] (τ : S ⟶ X), τ ≫ p = 𝟙 S →
    ∀ (θ : (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ τ).obj
        ((boundedConstructibleUpperShriek ℓ p).obj (𝟙_ _)) ≅ dualizingComplex' ℓ S)
      (x : S.left),
    ∃ c : End (𝟙_ (Dᵇc((point k).left)⟦Profinite.padicAlgClRingObj ℓ⟧)),
      ∀ (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) (D : Over (Spec (.of k))) [LocallyOfFiniteType D.hom]
        [QuasiCompact D.hom] [IsSeparated D.hom] (i₁ i₂ : D ⟶ S) (sq : IsPullback i₁ i₂ σ τ)
        (B : Over (Spec (.of k))) [QuasiCompact B.hom] [IsProper B.hom] (j : B ⟶ D)
        [IsOpenImmersion j.left] [IsClosedImmersion j.left] (b : B.left),
        (∀ b' : B.left, b' = b) → i₁.left (j.left b) = x →
        (coincidenceSection p hσ sq θ.hom).localTerm j =
          (Module.length (B.left.presheaf.stalk b) (B.left.presheaf.stalk b)).toNat • c

/-- **Reduction of the proportionality of one-point local terms of curve endomorphisms to the
coincidence of sections.** `GraphSupportedClassSectionClassStatement` and
`SectionCoincidenceLocalTermProportionalStatement`, in universe `u`, imply
`CurveEndomorphismGraphPointLocalTermProportionalStatement` in universe `u`. -/
def CurveEndomorphismGraphPointLocalTermCoincidenceReductionStatement : Prop :=
  GraphSupportedClassSectionClassStatement.{u} →
    SectionCoincidenceLocalTermProportionalStatement.{u} →
      CurveEndomorphismGraphPointLocalTermProportionalStatement.{u}

end Langlands.Henniart.Laumon

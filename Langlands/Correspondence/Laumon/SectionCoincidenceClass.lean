import Langlands.MathlibBase
import WeilConjectures.TraceFormula.SupportedRestriction

/-!
# The coincidence class of two sections

Let `p : X ⟶ S` be a morphism of separated `k`-schemes of finite type and `σ, τ : S ⟶ X` two
sections of `p`. A section `σ` has a canonical class
`η_σ : ℚ̄_ℓ,S ≅ R(𝟙 S)^! ℚ̄_ℓ,S = R(σ ≫ p)^! ℚ̄_ℓ,S ≅ Rσ^! Rp^! ℚ̄_ℓ,S`
(`sectionClass`). For a cartesian square `i₁ ≫ σ = i₂ ≫ τ` with vertex `D`, the coincidence
scheme of `σ` and `τ`, the base-change exchange `Li₁^* Rσ^! ⟶ Ri₂^! Lτ^*`
(`coincidenceRestriction`) carries `η_σ` to the *coincidence class*
`κ(σ, τ) : ℚ̄_ℓ,D ⟶ Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S` (`coincidenceClass`), and an identification
`θ : Lτ^* Rp^! ℚ̄_ℓ,S ⟶ ω_S` turns it into a Borel–Moore section of `D` (`coincidenceSection`).
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Fact (ringChar k).Prime]
  [Fact (ringChar k ≠ ℓ)] {S X D : Over (Spec (.of k))}
  [LocallyOfFiniteType S.hom] [QuasiCompact S.hom] [IsSeparated S.hom]
  [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
  [LocallyOfFiniteType D.hom] [QuasiCompact D.hom] [IsSeparated D.hom]

/-- The *class of a section* `σ` of `p : X ⟶ S`:
`ℚ̄_ℓ,S ≅ R(𝟙 S)^! ℚ̄_ℓ,S = R(σ ≫ p)^! ℚ̄_ℓ,S ≅ Rσ^! Rp^! ℚ̄_ℓ,S`. -/
def sectionClass (p : X ⟶ S) (σ : S ⟶ X) (hσ : σ ≫ p = 𝟙 S) :
    𝟙_ (Dᵇc(S.left)⟦Profinite.padicAlgClRingObj ℓ⟧) ⟶
      (boundedConstructibleUpperShriek ℓ σ).obj
        ((boundedConstructibleUpperShriek ℓ p).obj (𝟙_ _)) :=
  (boundedConstructibleUpperShriekId ℓ S).inv.app (𝟙_ _) ≫
    eqToHom (by rw [hσ]) ≫
    (boundedConstructibleUpperShriekComp_padicAlgCl ℓ σ p).hom.app (𝟙_ _)

variable {ℓ} {σ τ : S ⟶ X} {i₁ i₂ : D ⟶ S}

/-- Compact-support base change `Lτ^* Rσ_! ≅ Ri₂_! Li₁^*` in a cartesian square
`i₁ ≫ σ = i₂ ≫ τ`. -/
def coincidenceLowerShriekBaseChangeIso (sq : IsPullback i₁ i₂ σ τ) :
    boundedConstructibleLowerShriek ℓ σ ⋙
        boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ τ ≅
      boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ i₁ ⋙
        boundedConstructibleLowerShriek ℓ i₂ :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)

/-- Base change in a cartesian square `i₁ ≫ σ = i₂ ≫ τ`, right-adjoint form:
`Rσ^! Rτ_* ≅ Ri₁_* Ri₂^!`, the conjugate of `coincidenceLowerShriekBaseChangeIso`. -/
def coincidenceUpperShriekLowerStarIso (sq : IsPullback i₁ i₂ σ τ) :
    boundedConstructibleLowerStar ℓ τ ⋙ boundedConstructibleUpperShriek ℓ σ ≅
      boundedConstructibleUpperShriek ℓ i₂ ⋙ boundedConstructibleLowerStar ℓ i₁ :=
  conjugateIsoEquiv
    ((boundedConstructibleUpperShriekAdjunction ℓ σ).comp
      (boundedConstructibleUpperStarLowerStarAdjunction ℓ τ))
    ((boundedConstructibleUpperStarLowerStarAdjunction ℓ i₁).comp
      (boundedConstructibleUpperShriekAdjunction ℓ i₂))
    (coincidenceLowerShriekBaseChangeIso sq).symm

/-- The *base-change exchange* `Li₁^* Rσ^! M ⟶ Ri₂^! Lτ^* M` of a cartesian square
`i₁ ≫ σ = i₂ ≫ τ`: the `Li₁^* ⊣ Ri₁_*` adjoint of
`Rσ^! M ⟶ Rσ^! Rτ_* Lτ^* M ≅ Ri₁_* Ri₂^! Lτ^* M`, the unit of `Lτ^* ⊣ Rτ_*` followed by
`coincidenceUpperShriekLowerStarIso`. -/
def coincidenceRestriction (sq : IsPullback i₁ i₂ σ τ)
    (M : Dᵇc(X.left)⟦Profinite.padicAlgClRingObj ℓ⟧) :
    (boundedConstructibleUpperStar _ ℓ i₁).obj ((boundedConstructibleUpperShriek ℓ σ).obj M) ⟶
      (boundedConstructibleUpperShriek ℓ i₂).obj ((boundedConstructibleUpperStar _ ℓ τ).obj M) :=
  ((boundedConstructibleUpperStarLowerStarAdjunction ℓ i₁).homEquiv _ _).symm
    ((boundedConstructibleUpperShriek ℓ σ).map
        ((boundedConstructibleUpperStarLowerStarAdjunction ℓ τ).unit.app M) ≫
      ((coincidenceUpperShriekLowerStarIso sq).app _).hom)

/-- The *coincidence class* `κ(σ, τ) : ℚ̄_ℓ,D ⟶ Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S` of two sections `σ`, `τ`
of `p : X ⟶ S` along a cartesian square `i₁ ≫ σ = i₂ ≫ τ`:
`ℚ̄_ℓ,D ≅ Li₁^* ℚ̄_ℓ,S --Li₁^* η_σ--> Li₁^* Rσ^! Rp^! ℚ̄_ℓ,S ⟶ Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S`,
the restriction of the class of `σ` by the base-change exchange. -/
def coincidenceClass (p : X ⟶ S) (hσ : σ ≫ p = 𝟙 S) (sq : IsPullback i₁ i₂ σ τ) :
    𝟙_ (Dᵇc(D.left)⟦Profinite.padicAlgClRingObj ℓ⟧) ⟶
      (boundedConstructibleUpperShriek ℓ i₂).obj
        ((boundedConstructibleUpperStar _ ℓ τ).obj
          ((boundedConstructibleUpperShriek ℓ p).obj (𝟙_ _))) :=
  (Functor.Monoidal.εIso (boundedConstructibleUpperStar _ ℓ i₁)).hom ≫
    (boundedConstructibleUpperStar _ ℓ i₁).map (sectionClass ℓ p σ hσ) ≫
    coincidenceRestriction sq _

/-- The *coincidence section* of two sections `σ`, `τ` of `p : X ⟶ S` along a cartesian square
`i₁ ≫ σ = i₂ ≫ τ` and a morphism `θ : Lτ^* Rp^! ℚ̄_ℓ,S ⟶ ω_S`: the Borel–Moore section
`ℚ̄_ℓ,D --κ(σ, τ)--> Ri₂^! Lτ^* Rp^! ℚ̄_ℓ,S --Ri₂^! θ--> Ri₂^! ω_S ≅ ω_D` of `D`. -/
def coincidenceSection (p : X ⟶ S) (hσ : σ ≫ p = 𝟙 S) (sq : IsPullback i₁ i₂ σ τ)
    (θ : (boundedConstructibleUpperStar _ ℓ τ).obj
        ((boundedConstructibleUpperShriek ℓ p).obj (𝟙_ _)) ⟶ dualizingComplex' ℓ S) :
    BorelMooreSection ℓ D :=
  coincidenceClass p hσ sq ≫ (boundedConstructibleUpperShriek ℓ i₂).map θ ≫
    (dualizingComplexComp ℓ i₂).hom

end Langlands.Henniart.Laumon

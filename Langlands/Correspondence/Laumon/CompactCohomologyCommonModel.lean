import Langlands.MathlibBase
import Langlands.Correspondence.Laumon.EulerPoincare
import Langlands.LinearAlgebra.CochainEulerCharacteristic

/-!
# A common finite free model for compactly supported cohomology

When finite and ℓ-adic compactly supported cohomology are computed by extending
scalars from the same bounded finite free cochain complex, their Euler
characteristics agree.
-/

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped AlgebraicGeometry.ProEtale

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived

namespace Langlands.Henniart.Laumon

variable {k : Type u} [Field k] [Fintype k] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar k ≠ ℓ)] {Y : Over (Spec (.of k))} [LocallyOfFiniteType Y.hom]
  [QuasiCompact Y.hom] [IsSeparated Y.hom]
  {Λ : Type (u + 1)} [Field Λ] {R : Type v} [CommRing R] [Nontrivial R]

/-- The two scalar extensions of one bounded finite free cochain complex over `R` give
the degreewise `Module.finrank` values used in the compact-support Euler characteristics.
The étale input is an arbitrary sheaf of modules over the field `Λ`. `Module.finrank`
is the dimension in finite dimension and is zero in infinite dimension. -/
def HasCommonCompactCohomologyModel (f : R →+* Λ) (g : R →+* PadicAlgCl ℓ)
    (G : Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} Λ))
    (K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧) : Prop :=
  ∃ (P : CochainComplex (ModuleCat.{u + 1} R) ℤ) (a b : ℤ),
    P.IsStrictlyGE a ∧ P.IsStrictlyLE b ∧
    (∀ i, Module.Free R (P.X i)) ∧ (∀ i, Module.Finite R (P.X i)) ∧
    (∀ i, Module.finrank Λ (torsionCompactCohomology Λ Y.hom G i) =
      Module.finrank Λ
        ((((ModuleCat.extendScalars.{v, u + 1, u + 1} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology i)) ∧
    (∀ i, compactCohomologyDimension k ℓ Y K i =
      Module.finrank (PadicAlgCl ℓ)
        ((((ModuleCat.extendScalars.{v, 0, u + 1} g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homology i))

/-- A common bounded finite free model gives equal compact-support Euler characteristics. -/
theorem compactEulerCharacteristic_eq_of_common_model
    {f : R →+* Λ} {g : R →+* PadicAlgCl ℓ}
    {G : Sheaf Y.left.smallEtaleTopology (ModuleCat.{u + 1} Λ)}
    {K : Dᵇc(Y.left)⟦Profinite.padicAlgClRingObj ℓ⟧}
    (h : HasCommonCompactCohomologyModel (Y := Y) f g G K) :
    torsionCompactEulerCharacteristic Λ Y.hom G = compactEulerCharacteristic k ℓ Y K := by
  obtain ⟨P, a, b, hGE, hLE, hFree, hFinite, hG, hK⟩ := h
  let : P.IsStrictlyGE a := hGE
  let : P.IsStrictlyLE b := hLE
  let : ∀ i, Module.Free R (P.X i) := hFree
  let : ∀ i, Module.Finite R (P.X i) := hFinite
  have hP := P.finrankSupport_finite_of_isStrictlyBounded a b
  calc
    torsionCompactEulerCharacteristic Λ Y.hom G =
        (((ModuleCat.extendScalars.{v, u + 1, u + 1} f).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homologyEulerChar := by
      exact finsum_congr fun i ↦
        congrArg (fun d : ℕ ↦ (i.negOnePow : ℤ) * (d : ℤ)) (hG i)
    _ = (((ModuleCat.extendScalars.{v, 0, u + 1} g).mapHomologicalComplex
          (ComplexShape.up ℤ)).obj P).homologyEulerChar :=
      HomologicalComplex.homologyEulerChar_extendScalars_eq.{v, u + 1, 0, u + 1} f g P hP
    _ = compactEulerCharacteristic k ℓ Y K :=
      finsum_congr fun i ↦
        congrArg (fun d : ℕ ↦ (i.negOnePow : ℤ) * (d : ℤ)) (hK i).symm

end Langlands.Henniart.Laumon

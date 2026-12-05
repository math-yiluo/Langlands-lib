import Langlands.Cohomology.ArtinComparison.AnalyticAlgebraFibres
import Langlands.Cohomology.ArtinComparison.BoundedCoveringLocalFreeness
import Langlands.Cohomology.ArtinComparison.ComplexSectionPoints
import Mathlib.AlgebraicGeometry.Morphisms.Finite
import Mathlib.RingTheory.TensorProduct.Basic

/-! # Proper GAGA for finite locally free complex algebras -/

noncomputable section

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite TopologicalSpace
open Langlands.AlgebraicGeometry.PointTopology
open scoped TensorProduct

namespace Langlands.Cohomology.ArtinComparison

variable {X Y R : Over (Spec (.of ℂ))}
variable {A : (complexPoints R).Sheaf CommRingCat}

local notation "complexMap" => CategoryTheory.Functor.map (schemePointTopCatFunctor ℂ ℂ)

theorem complexZariskiOpen_map_mem_image (j : X ⟶ R) [IsOpenImmersion j.left]
    {U : X.left.Opens} (x : complexZariskiOpen X U) :
    complexMap j x.1 ∈ complexZariskiOpen R (j.left ''ᵁ U) := by
  have hx : x.1 ∈ complexZariskiOpen X (j.left ⁻¹ᵁ j.left ''ᵁ U) := by
    rw [j.left.preimage_image_eq]
    exact x.2
  exact (complexZariskiOpen_mem_map j).mpr hx

/-- Section and residue-field comparisons over an open part of the proper base. -/
structure FiniteGAGAComparison (s : complexHolomorphicSheaf R ⟶ A)
    (j : X ⟶ R) [IsOpenImmersion j.left] (q : Y ⟶ X) where
  /-- The algebraic sections map to sections of the analytic algebra. -/
  sectionMap (U : X.left.Opens) :
    Γ(Y.left, q.left ⁻¹ᵁ U) ⟶ A.presheaf.obj (op (complexZariskiOpen R (j.left ''ᵁ U)))
  sectionMap_restrict {U V : X.left.Opens} (h : V ≤ U) :
    Y.left.presheaf.map (homOfLE (q.left.preimage_mono h)).op ≫ sectionMap V =
      sectionMap U ≫ A.presheaf.map
        (homOfLE (complexZariskiOpen_mono R (j.left.image_mono h))).op
  /-- The algebraic fibre over a complex point equals the analytic residue-field fibre. -/
  fibreEquiv (U : X.left.Opens) (hU : IsAffineOpen U) (x : complexZariskiOpen X U) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    (ℂ ⊗[Γ(X.left, U)] Γ(Y.left, q.left ⁻¹ᵁ U)) ≃ₐ[ℂ]
      analyticAlgebraFibre s (complexMap j x.1)
  fibreEquiv_tmul (U : X.left.Opens) (hU : IsAffineOpen U) (x : complexZariskiOpen X U)
      (b : Γ(Y.left, q.left ⁻¹ᵁ U)) :
    letI := complexSectionAlgebra X U
    letI := (q.left.app U).hom.toAlgebra
    letI := (complexSectionEvaluate x).toRingHom.toAlgebra
    fibreEquiv U hU x (1 ⊗ₜ[Γ(X.left, U)] b) =
      Ideal.Quotient.mk _ (A.presheaf.germ (complexZariskiOpen R (j.left ''ᵁ U))
        (complexMap j x.1) (complexZariskiOpen_map_mem_image j x) (sectionMap U b))

/-- Proper GAGA algebraizes a finite locally free analytic algebra by a finite flat
scheme. Over any algebraic open subscheme, the comparison includes the map on
sections and its compatibility with the complex residue-field fibre. -/
def ProperFiniteLocallyFreeGAGAStatement : Prop :=
  ∀ (R : Over (Spec (.of ℂ))) [Smooth R.hom] [IsProper R.hom]
    (A : (complexPoints R).Sheaf CommRingCat) (s : complexHolomorphicSheaf R ⟶ A),
    IsFiniteLocallyFreeAnalyticAlgebra s →
    ∃ (B : Over (Spec (.of ℂ))) (p : B ⟶ R), IsFinite p.left ∧ Flat p.left ∧
      ∀ (X Y : Over (Spec (.of ℂ))) (j : X ⟶ R) [IsOpenImmersion j.left]
        (q : Y ⟶ X) (i : Y ⟶ B), IsPullback q.left i.left j.left p.left →
        Nonempty (FiniteGAGAComparison s j q)

end Langlands.Cohomology.ArtinComparison

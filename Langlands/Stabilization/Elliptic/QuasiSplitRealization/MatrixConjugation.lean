import Langlands.GroupScheme.Absolute.RationalSubgroupContainment
import Langlands.GroupScheme.Rational.SplitRankTransport
import Langlands.GroupScheme.Dynamic.GeneralLinearRationalPoints
import Langlands.GroupScheme.MatrixRepresentation.RationalDualConjugateIrreducibility
import Langlands.GroupScheme.MatrixRepresentation.CoordinateLineWeightPositivity
import Langlands.AlgebraicGeometry.SmoothReducedProof

/-! # Lifting equality and conjugacy of rational matrix images -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Matrix
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option autoImplicit false
set_option maxHeartbeats 800000

namespace Langlands.Stabilization.Elliptic.QuasiSplitRealization

universe u

variable {k : Type u} [Field k] [IsAlgClosed k] {n : ℕ}
    {G H : GroupScheme (Spec (CommRingCat.of k))}
    (ρ : MatrixRepresentation G (Fin n)) (τ : MatrixRepresentation H (Fin n))

/-- Containment of rational matrix images gives containment of subgroup functors. -/
theorem range_le_of_matrix_le [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom]
    (hτ : IsClosedSubgroup τ) (h : ρ.rationalMatrix.range ≤ τ.rationalMatrix.range) :
    SubgroupFunctor.range ρ ≤ SubgroupFunctor.range τ := by
  apply SubgroupFunctor.range_le_of_algClosed_points hτ
  rintro _ ⟨x, rfl⟩
  obtain ⟨y, hy⟩ := h (show ρ.rationalMatrix x ∈ ρ.rationalMatrix.range from ⟨x, rfl⟩)
  exact ⟨y, (rationalPointsEquiv n (CommRingCat.of k)).injective hy⟩

section Reduced

variable [IsReduced G.X.left] [LocallyOfFiniteType G.X.hom]
    [IsReduced H.X.left] [LocallyOfFiniteType H.X.hom]
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (h : ρ.rationalMatrix.range = τ.rationalMatrix.range)

/-- Two reduced closed matrix models with identical rational images are isomorphic. -/
def matrixImageIso : G ≅ H := by
  have h₁ : IsClosedImmersion ρ.hom.hom.left := hρ
  have h₂ : IsClosedImmersion τ.hom.hom.left := hτ
  have hr : (SubgroupFunctor.range τ).IsRepresentedBy ρ :=
    ⟨Over.mono_of_mono_left _, le_antisymm (range_le_of_matrix_le ρ τ hτ h.le)
      (range_le_of_matrix_le τ ρ hρ h.ge)⟩
  have ht : (SubgroupFunctor.range τ).IsRepresentedBy τ := ⟨Over.mono_of_mono_left _, rfl⟩
  exact hr.isoOfIsRepresentedBy ht

theorem matrixImageIso_hom_comp : (matrixImageIso ρ τ hρ hτ h).hom ≫ τ = ρ := by
  unfold matrixImageIso
  exact SubgroupFunctor.IsRepresentedBy.isoOfIsRepresentedBy_hom_comp _ _

end Reduced

/-- A normalizing matrix acts by an automorphism of the connected reductive group. -/
theorem exists_lift_conj (hρ : IsClosedSubgroup ρ) (hG : IsConnectedReductive G)
    (x : GL (Fin n) k) (hx : x ∈ Subgroup.normalizer (ρ.rationalMatrix.range : Set _)) :
    ∃ e : G ≅ G, ∀ y : rationalPoints G,
      ρ.rationalMatrix (y ≫ e.hom.hom.hom) = x * ρ.rationalMatrix y * x⁻¹ := by
  have := hG.smooth
  have : IsReduced G.X.left :=
    Langlands.AlgebraicGeometry.SmoothReducedProof.isReduced_of_smooth_over_field k _ G.X.hom
  let p := CocharacterDiagonal.rationalMatrixPoint (R := CommRingCat.of k) x
  have hp : IsClosedSubgroup (ρ.conjugate p) :=
    hρ.comp_iso ((GeneralLinear.groupScheme (Fin n) (CommRingCat.of k)).innerIso p)
  have he (y : rationalPoints G) : (ρ.conjugate p).rationalMatrix y =
      x * ρ.rationalMatrix y * x⁻¹ := by
    dsimp only [p]
    rw [MatrixRepresentation.conjugate_rationalMatrix,
      MatrixRepresentation.standard_rationalMatrix_rationalMatrixPoint]
  have hr : (ρ.conjugate p).rationalMatrix.range = ρ.rationalMatrix.range := by
    apply le_antisymm
    · rintro _ ⟨y, rfl⟩
      rw [he]
      exact (hx _).mp ⟨y, rfl⟩
    · intro z hz
      have hm : x⁻¹ * z * x ∈ ρ.rationalMatrix.range := by
        apply (hx _).mpr
        simpa [mul_assoc] using hz
      obtain ⟨y, hy⟩ := hm
      refine ⟨y, ?_⟩
      rw [he, hy]
      group
  let e := matrixImageIso (ρ.conjugate p) ρ hp hρ hr
  have hf : ρ.restrict e.hom = ρ.conjugate p := matrixImageIso_hom_comp _ _ hp hρ hr
  refine ⟨e, fun y => ?_⟩
  rw [← MatrixRepresentation.rationalMatrix_restrict, hf, he]

end Langlands.Stabilization.Elliptic.QuasiSplitRealization

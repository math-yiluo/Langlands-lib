import Langlands.Representation.RealReductive.QuadraticTangentStatement
import Langlands.Representation.RealReductive.PolynomialCoordinatesProof
import Mathlib.Analysis.Calculus.FDeriv.Bilinear
import Mathlib.Topology.Algebra.Module.FiniteDimensionBilinear
import Mathlib.LinearAlgebra.Dual.Lemmas
import Mathlib.LinearAlgebra.Basis.VectorSpace

open Module
noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive

namespace QuadraticTangent
variable {E F : Type*} [AddCommGroup E] [Module ℝ E] [AddCommGroup F] [Module ℝ F]
    {s : Set E} {x v : E}

theorem vector (hv : QuadraticTangent s x v) (B : E →ₗ[ℝ] E →ₗ[ℝ] F) (l : E →ₗ[ℝ] F)
    (c : F) (h : ∀ y ∈ s, B y y + l y + c = 0) : B v x + B x v + l v = 0 := by
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro φ
  rw [map_add, map_add]
  apply hv (B.compr₂ φ) (φ.comp l) (φ c)
  intro y hy
  change φ (B y y) + φ (l y) + φ c = 0
  simpa only [map_add, map_zero] using congrArg φ (h y hy)

theorem subspace (hv : QuadraticTangent s x v) (W : Subspace ℝ F) (l : E →ₗ[ℝ] F)
    (c : F) (h : ∀ y ∈ s, l y + c ∈ W) : l v ∈ W := by
  apply (Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff W _).mp
  intro φ hφ
  have hz := hv 0 (φ.comp l) (φ c) (by
    intro y hy
    simpa using ((W.mem_dualAnnihilator φ).mp hφ _ (h y hy)))
  simpa using hz

private def equations (s : Set E) :
    Submodule ℝ ((E →ₗ[ℝ] E →ₗ[ℝ] ℝ) × Dual ℝ E × ℝ) where
  carrier := {t | ∀ y ∈ s, t.1 y y + t.2.1 y + t.2.2 = 0}
  zero_mem' := by intro y _; simp
  add_mem' := by
    intro a b ha hb y hy
    simp only [Prod.fst_add, Prod.snd_add, LinearMap.add_apply]
    rw [add_add_add_comm (a.1 y y), add_add_add_comm, ha y hy, hb y hy, add_zero]
  smul_mem' := by
    intro r a ha y hy
    simp only [Prod.smul_fst, Prod.smul_snd, LinearMap.smul_apply, ← smul_add, ha y hy, smul_zero]

private def variation (s : Set E) (x v : E) : equations s →ₗ[ℝ] ℝ where
  toFun t := t.val.1 v x + t.val.1 x v + t.val.2.1 v
  map_add' a b := by simp; abel
  map_smul' r a := by simp [mul_add]

end QuadraticTangent

open QuadraticTangent in
theorem quadraticTangent (E : Type*) [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] : QuadraticTangentStatement E := by
  intro s
  let ambient := (E →ₗ[ℝ] E →ₗ[ℝ] ℝ) × Dual ℝ E × ℝ
  have finiteBasis (V : Type _) [AddCommGroup V] [Module ℝ V] [FiniteDimensional ℝ V]
      (W : Submodule ℝ V) : Basis (Fin (finrank ℝ W)) ℝ W := Module.finBasis ℝ W
  let b := finiteBasis ambient (equations s)
  let p := fun x : E => fun i => (b i).val.1 x x + (b i).val.2.1 x + (b i).val.2.2
  refine ⟨_, p, HasPolynomialCoordinates.pi ?_, fun x hx => funext fun i => (b i).property x hx, ?_⟩
  · intro i
    have hi := HasPolynomialCoordinates.linear (LinearMap.id (R := ℝ) (M := E))
    exact ((hi.bilinear (b i).val.1 hi).add (.linear (b i).val.2.1)).add (.const _)
  intro x v
  have hd := fun i => (((b i).val.1.toContinuousBilinearMap.hasFDerivAt_of_bilinear
    (hasFDerivAt_id (𝕜 := ℝ) x) (hasFDerivAt_id (𝕜 := ℝ) x)).add
      (b i).val.2.1.toContinuousLinearMap.hasFDerivAt).add_const (b i).val.2.2
  have hp := hasFDerivAt_pi.mpr hd
  have he (i) : fderiv ℝ p x v i = variation s x v (b i) := by
    have hp' : HasFDerivAt p _ x := hp
    rw [hp'.fderiv]
    change (b i).val.1 x v + (b i).val.1 v x + (b i).val.2.1 v =
      (b i).val.1 v x + (b i).val.1 x v + (b i).val.2.1 v
    rw [add_comm ((b i).val.1 x v)]
  constructor
  · intro hv B l c hc
    have hz : variation s x v = 0 := b.ext fun i => by rw [← he, hv]; rfl
    exact DFunLike.congr_fun hz ⟨(B, l, c), hc⟩
  · intro hv
    funext i
    rw [he]
    exact hv _ _ _ (b i).property

end Langlands.RealReductive

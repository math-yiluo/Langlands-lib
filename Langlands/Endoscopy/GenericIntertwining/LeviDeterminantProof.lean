import Langlands.Endoscopy.GenericIntertwining.LeviDeterminant

/-! # Splitting the determinant on a dual Levi weight space -/

namespace Langlands.Endoscopy.GenericIntertwining.LiftScalar

variable {T : Type*} [AddCommGroup T]

theorem HasWeights.det {Y : Type*} [AddCommGroup Y] [Module ℂ Y]
    {m : Module.End ℂ Y} {torus : T →+ Additive ℂˣ} {s : Finset T} (h : HasWeights m torus s) :
    LinearMap.det m = ((torus (∑ α ∈ s, α)).toMul : ℂ) := by
  obtain ⟨f, b, hu, hd⟩ := h
  rw [← LinearMap.det_toMatrix b, Matrix.det_of_isUpperTriangular hu,
    map_sum, toMul_sum, Units.coe_prod, ← Finset.prod_coe_sort (s := s)]
  apply Fintype.prod_equiv f
  exact hd

theorem leviDeterminant : LeviDeterminantStatement := by
  intro T _ Y _ _ Z _ _ A P torus s h
  obtain ⟨j, m, he, hm⟩ := h
  rw [he, map_mul, hm.det]
  exact congrArg (_ * ·) (LinearMap.det_conj P j)

end Langlands.Endoscopy.GenericIntertwining.LiftScalar

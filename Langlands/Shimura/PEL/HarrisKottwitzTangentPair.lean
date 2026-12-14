import Mathlib.LinearAlgebra.Determinant
import Mathlib.LinearAlgebra.Dual.Lemmas

/-! # The determinant along a polarized tangent space -/
noncomputable section
namespace Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod
open Module LinearMap

variable {k X T : Type*} [Field k] [AddCommGroup X] [Module k X] [Module.Finite k X]
  [AddCommGroup T] [Module k T] [Module.Finite k T]

/-- An isotropic embedding of the tangent space of half the ambient dimension. -/
structure TangentPair (k X T : Type*) [Field k] [AddCommGroup X] [Module k X]
    [AddCommGroup T] [Module k T] where
  incl : T →ₗ[k] X
  inj : Function.Injective incl
  pairing : X ≃ₗ[k] Dual k X
  isotropic : ∀ t u, pairing (incl t) (incl u) = 0
  dimension : finrank k X = 2 * finrank k T

namespace TangentPair
variable (P : TangentPair k X T)

/-- Pair against the embedded tangent space. -/
def proj : X →ₗ[k] Dual k T := P.incl.dualMap.comp P.pairing.toLinearMap

omit [Module.Finite k X] [Module.Finite k T] in
theorem proj_surjective : Function.Surjective P.proj :=
  (LinearMap.dualMap_surjective_of_injective P.inj).comp P.pairing.surjective

omit [Module.Finite k T] in
theorem range_eq_ker : range P.incl = ker P.proj := by
  apply Submodule.eq_of_le_of_finrank_eq
  · rintro _ ⟨t, rfl⟩
    rw [mem_ker]
    exact LinearMap.ext (fun u => P.isotropic t u)
  · have h := P.proj.finrank_range_add_finrank_ker
    rw [LinearMap.range_eq_top.mpr P.proj_surjective, finrank_top,
      Subspace.dual_finrank_eq, P.dimension] at h
    rw [LinearMap.finrank_range_of_inj P.inj]
    omega

private theorem det_intertwine {Y Z : Type*} [AddCommGroup Y] [Module k Y]
    [AddCommGroup Z] [Module k Z] (e : Y ≃ₗ[k] Z) (f : Module.End k Y)
    (g : Module.End k Z) (h : ∀ y, e (f y) = g (e y)) :
    LinearMap.det f = LinearMap.det g := by
  rw [← LinearMap.det_conj f e]
  congr 1
  apply LinearMap.ext
  intro x
  simp [h]

/-- For an operator preserving the tangent space, its adjoint on that space
accounts for the quotient determinant. -/
theorem det (a : Module.End k X) (b c : Module.End k T)
    (hb : ∀ t, a (P.incl t) = P.incl (b t))
    (hc : ∀ x t, P.pairing (a x) (P.incl t) = P.pairing x (P.incl (c t))) :
    LinearMap.det a = LinearMap.det b * LinearMap.det c := by
  have hq (x : X) : P.proj (a x) = c.dualMap (P.proj x) := LinearMap.ext (hc x)
  have hs : ker P.proj ≤ (ker P.proj).comap a := by
    intro x hx
    rw [Submodule.mem_comap, mem_ker, hq, mem_ker.mp hx, map_zero]
  rw [LinearMap.det_eq_det_mul_det (ker P.proj) a hs]
  congr 1
  · let e := (LinearEquiv.ofInjective P.incl P.inj).trans (LinearEquiv.ofEq _ _ P.range_eq_ker)
    symm
    apply det_intertwine e
    intro y
    exact Subtype.ext (hb y).symm
  · rw [← LinearMap.det_dualMap c]
    apply det_intertwine (P.proj.quotKerEquivOfSurjective P.proj_surjective)
    intro y
    obtain ⟨x, rfl⟩ := (ker P.proj).mkQ_surjective y
    exact hq x

/-- The factorization applies to a whole family with common coefficients,
as in the determinant condition for an order basis. -/
theorem det_sum {I : Type*} [Fintype I] (a : I → Module.End k X) (b c : I → Module.End k T)
    (hb : ∀ i t, a i (P.incl t) = P.incl (b i t))
    (hc : ∀ i x t, P.pairing (a i x) (P.incl t) = P.pairing x (P.incl (c i t)))
    (z : I → k) :
    LinearMap.det (∑ i, z i • a i) =
      LinearMap.det (∑ i, z i • b i) * LinearMap.det (∑ i, z i • c i) := by
  apply P.det
  · intro t
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, hb, map_sum, map_smul]
  · intro x t
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, map_sum, map_smul, hc]

end TangentPair
end Langlands.Shimura.PEL.KottwitzPointCount.CrystalPeriod

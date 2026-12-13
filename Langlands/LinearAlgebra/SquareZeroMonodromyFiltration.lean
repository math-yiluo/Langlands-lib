import Langlands.LinearAlgebra.ScalarKernelSemisimplicity

/-! # A square-zero operator with a prescribed filtration -/

open Module Module.End

namespace Langlands.LinearAlgebra

variable {k V W D : Type*} [Field k] [AddCommGroup V] [Module k V] [AddCommGroup W] [Module k W]
  [AddCommGroup D] [Module k D]

/-- The embedding `e` identifies `W` with the kernel of `N`, carrying the image of `i`
onto the image of `N`. The action `U` corresponds to `T` on this kernel. -/
def HasSquareZeroFiltration (T N : End k V) (U : End k W) (e : W →ₗ[k] V) (i : D →ₗ[k] W) : Prop :=
  Function.Injective e ∧ Function.Exact e N ∧ LinearMap.range N = LinearMap.range (e.comp i) ∧
    T.comp e = e.comp U

namespace HasSquareZeroFiltration

variable {T N : End k V} {U : End k W} {e : W →ₗ[k] V} {i : D →ₗ[k] W}

theorem baseChange (h : HasSquareZeroFiltration T N U e i) (L : Type*) [Field L] [Algebra k L] :
    HasSquareZeroFiltration (T.baseChange L) (N.baseChange L) (U.baseChange L) (e.baseChange L)
      (i.baseChange L) := by
  refine ⟨Module.Flat.lTensor_preserves_injective_linearMap e h.1,
    Module.Flat.lTensor_exact L h.2.1, ?_, ?_⟩
  · let q := (LinearMap.range N).mkQ
    have hq : Function.Exact (e.comp i) q := by
      rw [LinearMap.exact_iff, ← h.2.2.1, Submodule.ker_mkQ]
    have h₁ : Function.Exact (N.baseChange L) (q.baseChange L) :=
      Module.Flat.lTensor_exact L (LinearMap.exact_map_mkQ_range N)
    have h₂ : Function.Exact ((e.comp i).baseChange L) (q.baseChange L) :=
      Module.Flat.lTensor_exact L hq
    rw [← LinearMap.baseChange_comp, ← h₁.linearMap_ker_eq, h₂.linearMap_ker_eq]
  · rw [← LinearMap.baseChange_comp, h.2.2.2, LinearMap.baseChange_comp]

theorem pow (h : HasSquareZeroFiltration T N U e i) (n : ℕ) :
    HasSquareZeroFiltration (T ^ n) N (U ^ n) e i := by
  refine ⟨h.1, h.2.1, h.2.2.1, ?_⟩
  induction n with
  | zero => rw [pow_zero, pow_zero]; rfl
  | succ n ih =>
    rw [pow_succ', pow_succ']
    ext x
    change T (((T ^ n).comp e) x) = e (U ((U ^ n) x))
    rw [ih]
    exact LinearMap.congr_fun h.2.2.2 _

theorem mul_eq_smul (h : HasSquareZeroFiltration T N U e i) {a : k}
    (ha : U.eigenspace a = LinearMap.range i) : T * N = a • N := by
  ext x
  obtain ⟨y, hy⟩ := h.2.2.1.le (LinearMap.mem_range_self N x)
  change e (i y) = N x at hy
  have hy' := mem_eigenspace_iff.mp (ha.ge (LinearMap.mem_range_self i y))
  change T (N x) = a • N x
  rw [← hy, ← LinearMap.comp_apply, h.2.2.2, LinearMap.comp_apply, hy', map_smul]

private theorem factor_sub_one (h : HasSquareZeroFiltration T N U e i) (hN : N * T = N) :
    ∃ p : V →ₗ[k] W, HasScalarKernel T U p 1 := by
  obtain ⟨r, hr⟩ := e.exists_leftInverse_of_injective (LinearMap.ker_eq_bot.mpr h.1)
  let p := r.comp (T - 1)
  have hp (x : V) : e (p x) = T x - x := by
    have hx : N (T x - x) = 0 := by
      rw [map_sub, ← mul_apply, hN, sub_self]
    obtain ⟨y, hy⟩ := (h.2.1 _).mp hx
    change e (r (T x - x)) = _
    rw [← hy, ← LinearMap.comp_apply r, hr, LinearMap.id_apply]
  refine ⟨p, LinearMap.ext fun x => h.1 ?_, fun x hx => ?_⟩
  · change e (U (p x)) = e (p (T x))
    rw [← LinearMap.comp_apply, ← h.2.2.2, LinearMap.comp_apply, hp, map_sub, hp]
  · rw [one_smul, ← sub_eq_zero, ← hp, hx, map_zero]

theorem isSemisimple [FiniteDimensional k W] (h : HasSquareZeroFiltration T N U e i)
    (hN : N * T = N) (hs : U.IsSemisimple) (h1 : ¬ U.HasEigenvalue 1) : T.IsSemisimple := by
  obtain ⟨_, hp⟩ := h.factor_sub_one hN
  exact hp.isSemisimple hs h1

theorem eigenvalue_or (h : HasSquareZeroFiltration T N U e i) (hN : N * T = N)
    {z : k} (hz : T.HasEigenvalue z) : z = 1 ∨ U.HasEigenvalue z := by
  obtain ⟨_, hp⟩ := h.factor_sub_one hN
  exact hp.eigenvalue_or hz

theorem eigenspace_le_ker (hN : N * T = N) {z : k} (hz : z ≠ 1) :
    T.eigenspace z ≤ LinearMap.ker N := by
  intro x hx
  have hx' : z • N x = (1 : k) • N x := by
    rw [one_smul, ← map_smul, ← mem_eigenspace_iff.mp hx, ← mul_apply, hN]
  exact LinearMap.mem_ker.mpr (by_contra fun hn => hz (smul_left_injective k hn hx'))

private theorem fixed_in_ker (h : HasSquareZeroFiltration T N U e i) (h1 : ¬ U.HasEigenvalue 1)
    (x : V) (hx : T x = x) (hn : N x = 0) : x = 0 := by
  obtain ⟨y, rfl⟩ := (h.2.1 x).mp hn
  have hy : U y = (1 : k) • y := h.1 (by rw [one_smul, ← LinearMap.comp_apply,
    ← h.2.2.2, LinearMap.comp_apply, hx])
  by_cases h0 : y = 0
  · rw [h0, map_zero]
  exact (h1 (hasEigenvalue_of_hasEigenvector ⟨mem_eigenspace_iff.mpr hy, h0⟩)).elim

/-- Monodromy gives a bijection from the fixed eigenspace to the exceptional eigenspace. -/
theorem bijOn [FiniteDimensional k W] (h : HasSquareZeroFiltration T N U e i)
    (hN : N * T = N) (h1 : ¬ U.HasEigenvalue 1) {a : k} (ha : U.eigenspace a = LinearMap.range i)
    (ha1 : a ≠ 1) : Set.BijOn N (T.eigenspace 1 : Set V) (T.eigenspace a : Set V) := by
  have hu : Function.Injective (U - 1 : End k W) := by
    apply LinearMap.ker_eq_bot.mp
    rw [LinearMap.ker_eq_bot']
    intro x hx
    by_contra hn
    apply h1
    apply hasEigenvalue_of_hasEigenvector (x := x)
    refine ⟨mem_eigenspace_iff.mpr ?_, hn⟩
    simpa [sub_eq_zero] using hx
  refine ⟨fun x _ => mem_eigenspace_iff.mpr (LinearMap.congr_fun (h.mul_eq_smul ha) x), ?_, ?_⟩
  · intro x hx y hy he
    apply sub_eq_zero.mp
    apply h.fixed_in_ker h1
    · rw [map_sub, mem_eigenspace_iff.mp hx, mem_eigenspace_iff.mp hy, one_smul, one_smul]
    · rw [map_sub, he, sub_self]
  · intro y hy
    obtain ⟨z, rfl⟩ := (h.2.1 y).mp (eigenspace_le_ker hN ha1 hy)
    have hz : z ∈ U.eigenspace a := mem_eigenspace_iff.mpr (h.1 (by
      rw [← LinearMap.comp_apply, ← h.2.2.2, LinearMap.comp_apply, mem_eigenspace_iff.mp hy, map_smul]))
    obtain ⟨b, hb⟩ := ha.le hz
    have hz' : e z ∈ LinearMap.range N := h.2.2.1.ge ⟨b, congrArg e hb⟩
    obtain ⟨x, hx⟩ := hz'
    have htx : N (T x - x) = 0 := by rw [map_sub, ← mul_apply, hN, sub_self]
    obtain ⟨v, hv⟩ := (h.2.1 _).mp htx
    obtain ⟨w, hw⟩ := LinearMap.surjective_of_injective hu v
    have hew : T (e w) - e w = T x - x := by
      rw [← hv, ← hw, LinearMap.sub_apply, one_apply, map_sub,
        ← LinearMap.comp_apply, h.2.2.2, LinearMap.comp_apply]
    refine ⟨x - e w, mem_eigenspace_iff.mpr ?_, ?_⟩
    · rw [map_sub, one_smul]
      rw [← sub_eq_zero, sub_sub_sub_comm, ← hew, sub_self]
    · rw [map_sub, (h.2.1 _).mpr ⟨w, rfl⟩, sub_zero, hx]

end HasSquareZeroFiltration
end Langlands.LinearAlgebra

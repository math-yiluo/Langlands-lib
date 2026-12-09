import Langlands.Representation.RealReductive.CartanTraceForm
import Mathlib.Algebra.Lie.CartanExists

/-! # Regular Lie algebra elements in Cartan subalgebras -/

noncomputable section

set_option autoImplicit false

open LieAlgebra LieSubalgebra Module

universe u v

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

/-- The elements of a Cartan subalgebra for which the generalized zero eigenspace
of the adjoint endomorphism is the Cartan subalgebra. -/
def cartanRegularElements (h : LieSubalgebra ℝ R.lieAlgebra) : Set R.lieAlgebra :=
  {X | X ∈ h ∧ engel ℝ X = h}

/-- Every Cartan subalgebra contains an element whose Engel subalgebra is that Cartan. -/
theorem cartanRegularElements_nonempty {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) : (R.cartanRegularElements h).Nonempty := by
  classical
  let : h.IsCartanSubalgebra := hh
  let P (n : ℕ) := ∃ X ∈ h, finrank ℝ (engel ℝ X) = n
  have hP : ∃ n, P n := ⟨_, 0, h.zero_mem, rfl⟩
  obtain ⟨X, hX, hr⟩ := Nat.find_spec hP
  let E : {engel ℝ Y | Y ∈ h} := ⟨engel ℝ X, X, hX, rfl⟩
  have hle : h ≤ engel ℝ X := by
    intro Y hY
    rw [mem_engel_iff]
    let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
    refine ⟨1, ?_⟩
    rw [pow_one]
    exact congrArg (fun Z : h => (Z : R.lieAlgebra)) (trivial_lie_zero h h ⟨X, hX⟩ ⟨Y, hY⟩)
  have hmin : IsMin E := by
    rintro ⟨_, Y, hY, rfl⟩ he
    have hdim : finrank ℝ (engel ℝ X) ≤ finrank ℝ (engel ℝ Y) :=
      hr ▸ Nat.find_min' hP ⟨Y, hY, rfl⟩
    have heq : engel ℝ Y = engel ℝ X :=
      LieSubalgebra.toSubmodule_injective (Submodule.eq_of_le_of_finrank_le he hdim)
    exact heq.ge
  have hbot : IsBot E :=
    engel_isBot_of_isMin
      (Cardinal.natCast_le_aleph0.trans (Cardinal.aleph0_le_mk ℝ)) h E hle hmin
  refine ⟨X, hX, le_antisymm ?_ hle⟩
  intro Y hY
  have hzero : Y ∈ LieModule.genWeightSpace R.lieAlgebra (0 : h → ℝ) := by
    rw [LieModule.mem_genWeightSpace]
    intro Z
    have he : LieModule.toEnd ℝ h R.lieAlgebra Z = ad ℝ R.lieAlgebra (Z : R.lieAlgebra) :=
      LinearMap.ext fun _ => rfl
    rw [Pi.zero_apply, zero_smul, sub_zero, he]
    exact (mem_engel_iff ℝ (Z : R.lieAlgebra) Y).mp (hbot ⟨engel ℝ Z.1, Z, Z.2, rfl⟩ hY)
  rw [show LieModule.genWeightSpace R.lieAlgebra (0 : h → ℝ) = h.toLieSubmodule from
    LieAlgebra.rootSpace_zero_eq ℝ R.lieAlgebra h] at hzero
  exact hzero

/-- The adjoint kernel of a regular element in a Cartan is its Cartan subalgebra. -/
theorem ker_ad_eq_of_mem_cartanRegularElements {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements h) :
    LinearMap.ker (ad ℝ R.lieAlgebra X) = h.toSubmodule := by
  obtain ⟨hX, hE⟩ := hX
  apply le_antisymm
  · intro Y hY
    change Y ∈ h
    rw [← hE, mem_engel_iff]
    exact ⟨1, by simpa only [pow_one] using LinearMap.mem_ker.mp hY⟩
  · intro Y hY
    apply LinearMap.mem_ker.mpr
    let : IsLieAbelian h := R.isLieAbelian_of_isCartanSubalgebra hh
    exact congrArg (fun Z : h => (Z : R.lieAlgebra)) (trivial_lie_zero h h ⟨X, hX⟩ ⟨Y, hY⟩)

/-- The adjoint range is complementary to the Cartan at a regular Lie algebra element. -/
theorem isCompl_range_ad_of_mem_cartanRegularElements {h : LieSubalgebra ℝ R.lieAlgebra}
    (hh : R.IsCartanSubalgebra h) {X : R.lieAlgebra} (hX : X ∈ R.cartanRegularElements h) :
    IsCompl (LinearMap.range (ad ℝ R.lieAlgebra X)) h.toSubmodule := by
  let f := ad ℝ R.lieAlgebra X
  have hk : LinearMap.ker f = h.toSubmodule := R.ker_ad_eq_of_mem_cartanRegularElements hh hX
  have hd : Disjoint (LinearMap.range f) (LinearMap.ker f) := by
    rw [Submodule.disjoint_def]
    rintro _ ⟨Y, rfl⟩ hY
    have hY' : Y ∈ h := by
      rw [← hX.2, mem_engel_iff]
      exact ⟨2, by rw [pow_two, Module.End.mul_apply]; exact LinearMap.mem_ker.mp hY⟩
    exact LinearMap.mem_ker.mp (hk.symm ▸ hY' : Y ∈ LinearMap.ker f)
  rw [← hk]
  exact (Submodule.isCompl_iff_disjoint _ _ f.finrank_range_add_finrank_ker.ge).2 hd

end Langlands.RealReductive.RealReductiveGroup

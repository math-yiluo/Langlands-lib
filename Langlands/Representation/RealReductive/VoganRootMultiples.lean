import Langlands.Representation.RealReductive.VoganRootTriple
import Mathlib.Algebra.Lie.Sl2

/-! # Multiples of roots of a minimal pair -/

noncomputable section
set_option autoImplicit false
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace VoganRealRootTriple
variable {P : ParabolicPair R} {α : Module.Dual ℝ P.splitPart} (D : VoganRealRootTriple P α)

/-- The normalized coroot as a Lie algebra element. -/
def neutral : R.lieAlgebra := ⟨D.coroot,P.splitPart_le D.coroot.2⟩

theorem negative_mem : ((-R.lieCartan D.positive : R.lieAlgebra) : A) ∈ P.rootSpace (-α) :=
  (P.rootSpace (-α)).neg_mem (CoefficientShift.lieCartan_mem_rootSpace P D.positive_mem)

theorem neutral_lie {β : Module.Dual ℝ P.splitPart} {Y : R.lieAlgebra}
    (hY : (Y : A) ∈ P.rootSpace β) : ⁅D.neutral,Y⁆ = β D.coroot • Y :=
  Subtype.ext ((P.mem_rootSpace.mp hY).2 D.coroot)

theorem isSl2Triple : IsSl2Triple D.neutral D.positive (-R.lieCartan D.positive) := by
  refine ⟨fun h => ?_,Subtype.ext D.bracket,?_,?_⟩
  · have he : D.coroot = 0 := Subtype.ext (congrArg (fun X : R.lieAlgebra => (X : A)) h)
    have h2 := D.coroot_value
    rw [he,map_zero] at h2
    norm_num at h2
  · rw [D.neutral_lie D.positive_mem,D.coroot_value,two_smul,two_smul]
  · rw [D.neutral_lie D.negative_mem,LinearMap.neg_apply,D.coroot_value,neg_smul,two_smul,two_smul]

/-- Integrality in the real adjoint representation, by raising a weight vector
to a primitive vector. -/
theorem coroot_integral {β : Module.Dual ℝ P.splitPart} (hβ : P.IsRoot β) :
    ∃ k : ℤ, β D.coroot = (k : ℝ) := by
  obtain ⟨Y,hY,hY0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hβ.2
  let T : R.lieAlgebra := ⟨Y,(P.mem_rootSpace.mp hY).1⟩
  have hT0 : T ≠ 0 := fun h => hY0 (congrArg Subtype.val h)
  have ht := D.isSl2Triple
  let e := LieModule.toEnd ℝ R.lieAlgebra R.lieAlgebra D.positive
  let d := LieModule.toEnd ℝ R.lieAlgebra R.lieAlgebra D.neutral
  let weight (i : ℕ) := β D.coroot + 2 * (i : ℝ)
  have hweight (i : ℕ) : ⁅D.neutral,(e ^ i) T⁆ = weight i • (e ^ i) T :=
    ht.lie_h_pow_toEnd_e (D.neutral_lie (Y := T) hY) i
  have hvanish : ∃ i : ℕ, (e ^ i) T = 0 := by
    by_contra! hne
    have hinj : Function.Injective weight := by
      intro i j hij
      simpa [weight] using hij
    have hev (w : Set.range weight) : d.HasEigenvector w ((e ^ w.property.choose) T) := by
      set i := w.property.choose
      have hi : weight i = (w : ℝ) := w.property.choose_spec
      refine ⟨?_, hne i⟩
      rw [Module.End.mem_eigenspace_iff, ← hi]
      exact hweight i
    exact (Set.infinite_range_of_injective hinj) ((d.eigenvectors_linearIndependent _ _ hev).finite)
  obtain ⟨i, hi, hi'⟩ := Nat.exists_not_and_succ_of_not_zero_of_exists hT0 hvanish
  have hp : ht.HasPrimitiveVectorWith ((e ^ i) T) (weight i) := by
    refine ⟨hi, hweight i, ?_⟩
    rwa [IsSl2Triple.lie_e_pow_toEnd_e (R := ℝ) i]
  obtain ⟨n, hn⟩ := hp.exists_nat
  refine ⟨(n : ℤ) - 2 * i, ?_⟩
  push_cast
  exact eq_sub_of_add_eq hn

end VoganRealRootTriple

namespace ParabolicPair
variable (P : ParabolicPair R) {α : Module.Dual ℝ P.splitPart}

theorem root_multiple_le_two (hp : P.IsMinimal) (ha : P.IsRoot α) {r : ℝ}
    (hr : P.IsRoot (r • α)) : r ≤ 2 := by
  by_contra! h
  let D := P.rootTriple hp hr
  obtain ⟨k,hk⟩ := D.coroot_integral ha
  have he := D.coroot_value
  rw [LinearMap.smul_apply,smul_eq_mul,hk] at he
  have hk' : 0 < (k : ℝ) := pos_of_mul_pos_right (by rw [he]; norm_num : 0 < r * (k : ℝ)) (by linarith)
  have hk1 : 1 ≤ k := Int.add_one_le_of_lt (by exact_mod_cast hk' : 0 < k)
  have h1 : (1 : ℝ) ≤ k := by exact_mod_cast hk1
  nlinarith

theorem rootSpace_three_eq_bot (hp : P.IsMinimal) (ha : P.IsRoot α) :
    P.rootSpace ((3 : ℝ) • α) = ⊥ := by
  by_contra hn
  have := P.root_multiple_le_two hp ha (r := 3) ⟨smul_ne_zero (by norm_num) ha.1,hn⟩
  norm_num at this

theorem reduced_of_double_root (hp : P.IsMinimal) (ha : P.IsRoot α)
    (hd : P.IsRoot ((2 : ℝ) • α)) : P.IsReducedRoot α := by
  refine ⟨ha,fun hh => ?_⟩
  have he : P.IsRoot ((4 : ℝ) • ((1/2 : ℝ) • α)) := by
    rw [smul_smul,show (4 : ℝ) * (1/2) = 2 by norm_num]
    exact hd
  have := P.root_multiple_le_two hp hh he
  norm_num at this

/-- Every vector at twice a root is the bracket of two vectors at the root. -/
theorem double_root_bracket (hp : P.IsMinimal) (ha : P.IsRoot α) {Y : R.lieAlgebra}
    (hY : (Y : A) ∈ P.rootSpace ((2 : ℝ) • α)) :
    ∃ E F : R.lieAlgebra, (E : A) ∈ P.rootSpace α ∧ (F : A) ∈ P.rootSpace α ∧ ⁅E,F⁆ = Y := by
  let D := P.rootTriple hp ha
  let E := D.positive
  let F := -R.lieCartan E
  have hE : (E : A) ∈ P.rootSpace α := D.positive_mem
  have hF : (F : A) ∈ P.rootSpace (-α) := D.negative_mem
  have he : ⁅E,Y⁆ = 0 := by
    have h := P.lie_mem_rootSpace hE hY
    rw [show α + (2 : ℝ) • α = (3 : ℝ) • α by module,
      P.rootSpace_three_eq_bot hp ha,Submodule.mem_bot] at h
    exact Subtype.ext h
  have hf : ((⁅F,Y⁆ : R.lieAlgebra) : A) ∈ P.rootSpace α := by
    have h := P.lie_mem_rootSpace hF hY
    rwa [show -α + (2 : ℝ) • α = α by module] at h
  refine ⟨E,(4 : ℝ)⁻¹ • ⁅F,Y⁆,hE,(P.rootSpace α).smul_mem _ hf,?_⟩
  have hef : ⁅E,F⁆ = D.neutral := D.isSl2Triple.lie_e_f
  rw [lie_smul,leibniz_lie,he,lie_zero,add_zero,hef,D.neutral_lie hY,
    LinearMap.smul_apply,smul_eq_mul,D.coroot_value,smul_smul]
  norm_num

end ParabolicPair
end Langlands.RealReductive

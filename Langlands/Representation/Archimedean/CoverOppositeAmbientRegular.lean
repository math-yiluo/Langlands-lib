import Langlands.Representation.Archimedean.CoverOppositeWeightSupport
import Mathlib.Topology.Baire.Lemmas

/-!
# Ambient regularity in a parabolic chamber

The joint commutator weights of the ambient algebra give a finite collection
of hyperplanes that a split element in the given chamber can avoid.
-/

set_option autoImplicit false

noncomputable section

open Langlands.Archimedean Langlands.LinearLieGroup Langlands.Shimura NormedSpace

namespace Langlands.RealReductive.ParabolicPair

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)

private abbrev splitCommutator (H : P.splitPart) : Module.End ℝ 𝔸 :=
  LinearMap.mulLeft ℝ (H : 𝔸) - LinearMap.mulRight ℝ (H : 𝔸)

/-- The joint weight space for the commutators with the split component
acting on the ambient algebra. -/
def ambientSplitWeightSpace (α : Module.Dual ℝ P.splitPart) : Submodule ℝ 𝔸 :=
  ⨅ H : P.splitPart, (P.splitCommutator H).eigenspace (α H)

private theorem mem_ambientSplitWeightSpace {α : Module.Dual ℝ P.splitPart} {x : 𝔸} :
    x ∈ P.ambientSplitWeightSpace α ↔ ∀ H : P.splitPart,
      (H : 𝔸) * x - x * (H : 𝔸) = α H • x := by
  simp only [ambientSplitWeightSpace, Submodule.mem_iInf, Module.End.mem_eigenspace_iff,
    LinearMap.sub_apply, LinearMap.mulLeft_apply, LinearMap.mulRight_apply]

private theorem involutionTraceForm_splitCommutator (H : P.splitPart) (x y : 𝔸) :
    involutionTraceForm R.dagger (P.splitCommutator H x) y =
      involutionTraceForm R.dagger x (P.splitCommutator H y) := by
  change involutionTraceForm R.dagger ((H : 𝔸) * x - x * (H : 𝔸)) y =
    involutionTraceForm R.dagger x ((H : 𝔸) * y - y * (H : 𝔸))
  simp only [map_sub, LinearMap.sub_apply]
  rw [involutionTraceForm_mul_left, involutionTraceForm_mul_right, P.dagger_eq H H.property]

private theorem ambientSplitWeightSpace_decomposition :
    (⨆ α, P.ambientSplitWeightSpace α) = ⊤ ∧
      {α | P.ambientSplitWeightSpace α ≠ ⊥}.Finite := by
  let c := traceInnerProductCore R.dagger R.dagger_isPositive
  let := c.toNormedAddCommGroup
  let := InnerProductSpace.ofCore (inferInstance : PreInnerProductSpace.Core ℝ 𝔸)
  have hsym (H : P.splitPart) :
      LinearMap.IsSymmetric (𝕜 := ℝ) (E := 𝔸) (P.splitCommutator H) := by
    intro x y
    change involutionTraceForm R.dagger (P.splitCommutator H x) y =
      involutionTraceForm R.dagger x (P.splitCommutator H y)
    exact P.involutionTraceForm_splitCommutator H x y
  have hcomm : Pairwise (fun H J => Commute (P.splitCommutator H) (P.splitCommutator J)) := by
    intro H J _
    apply LinearMap.ext
    intro x
    change (H : 𝔸) * ((J : 𝔸) * x - x * (J : 𝔸)) -
      ((J : 𝔸) * x - x * (J : 𝔸)) * (H : 𝔸) =
      (J : 𝔸) * ((H : 𝔸) * x - x * (H : 𝔸)) -
        ((H : 𝔸) * x - x * (H : 𝔸)) * (J : 𝔸)
    have hHJ := P.commute H H.property J J.property
    have hright : (x * (H : 𝔸)) * (J : 𝔸) = (x * (J : 𝔸)) * (H : 𝔸) := by
      rw [mul_assoc, mul_assoc, hHJ]
    simp only [mul_sub, sub_mul, ← mul_assoc, hHJ, hright]
    abel
  refine ⟨?_, ?_⟩
  · apply top_unique
    rw [← LinearMap.IsSymmetric.iSup_iInf_eq_top_of_commute hsym hcomm]
    refine iSup_le fun χ x hx => ?_
    by_cases h0 : x = 0
    · rw [h0]
      exact (⨆ α, P.ambientSplitWeightSpace α).zero_mem
    have he (H : P.splitPart) : (H : 𝔸) * x - x * (H : 𝔸) = χ H • x :=
      Module.End.mem_eigenspace_iff.mp ((Submodule.mem_iInf _).mp hx H)
    let α : Module.Dual ℝ P.splitPart :=
      { toFun := χ
        map_add' H J := smul_left_injective ℝ h0 (by
          change χ (H + J) • x = (χ H + χ J) • x
          rw [← he (H + J), add_smul, ← he H, ← he J, Submodule.coe_add, add_mul, mul_add]
          abel)
        map_smul' t H := smul_left_injective ℝ h0 (by
          change χ (t • H) • x = (t * χ H) • x
          rw [← he (t • H), ← smul_smul, ← he H, Submodule.coe_smul, smul_mul_assoc,
            mul_smul_comm, smul_sub]) }
    exact le_iSup (P.ambientSplitWeightSpace) α ((P.mem_ambientSplitWeightSpace).mpr he)
  · have hi := (LinearMap.IsSymmetric.orthogonalFamily_iInf_eigenspaces hsym).independent
    exact WellFoundedGT.finite_ne_bot_of_iSupIndep
      (hi.comp (show Function.Injective (fun α : Module.Dual ℝ P.splitPart => ⇑α) from
        fun _ _ h => LinearMap.ext (congrFun h)))

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

private theorem dense_ne_zero_of_ne_zero {α : Module.Dual ℝ P.splitPart} (hα : α ≠ 0) :
    Dense {X : P.splitPart | α X ≠ 0} := by
  have he : {X : P.splitPart | α X ≠ 0} = (α.ker : Set P.splitPart)ᶜ := by
    ext X
    exact Iff.rfl
  rw [he, ← interior_eq_empty_iff_dense_compl, ← Set.not_nonempty_iff_eq_empty]
  intro h
  have hk := α.ker.eq_top_of_nonempty_interior' h
  exact hα (LinearMap.ker_eq_top.mp hk)

private theorem exists_ambientRegularElement :
    ∃ H : P.splitPart,
      (∀ α ≠ 0, P.ambientSplitWeightSpace α ≠ ⊥ → α H ≠ 0) ∧
      (∀ α, P.ambientSplitWeightSpace α ≠ ⊥ → α P.regularElement ≠ 0 →
        0 < α P.regularElement * α H) := by
  let S := {α | P.ambientSplitWeightSpace α ≠ ⊥}
  let T := {α ∈ S | α ≠ 0}
  let U := {α ∈ S | α P.regularElement ≠ 0}
  have hS : S.Finite := P.ambientSplitWeightSpace_decomposition.2
  have hT : T.Finite := hS.subset fun _ h => h.1
  have hU : U.Finite := hS.subset fun _ h => h.1
  let V : Set P.splitPart := ⋂ α ∈ T, {H | α H ≠ 0}
  have hV : Dense V := by
    let F (α : Module.Dual ℝ P.splitPart) : Set P.splitPart := {H | α H ≠ 0}
    change Dense (⋂ α ∈ T, F α)
    rw [← Set.sInter_image]
    refine (hT.image F).dense_sInter ?_ ?_
    · rintro _ ⟨α, _, rfl⟩
      exact (isClosed_eq α.continuous_of_finiteDimensional continuous_const).isOpen_compl
    · rintro _ ⟨α, hα, rfl⟩
      exact P.dense_ne_zero_of_ne_zero hα.2
  let O : Set P.splitPart := ⋂ α ∈ U, {H | 0 < α P.regularElement * α H}
  have hO : IsOpen O := hU.isOpen_biInter fun α _ => isOpen_lt continuous_const
    (continuous_const.mul α.continuous_of_finiteDimensional)
  have h₀ : P.regularElement ∈ O := by
    refine Set.mem_iInter₂.mpr fun α hα => ?_
    exact mul_self_pos.mpr hα.2
  obtain ⟨H, hHO, hHV⟩ := hV.inter_open_nonempty O hO ⟨P.regularElement, h₀⟩
  exact ⟨H, fun α ha hs => Set.mem_iInter₂.mp hHV α ⟨hs, ha⟩,
    fun α hs ha => Set.mem_iInter₂.mp hHO α ⟨hs, ha⟩⟩

private theorem commute_split_of_expUnit_of_weight_regular (H : P.splitPart)
    (hH : ∀ α ≠ 0, P.ambientSplitWeightSpace α ≠ ⊥ → α H ≠ 0)
    {x : 𝔸} (hx : Commute (expUnit 𝔸 (H : 𝔸) : 𝔸) x) (Y : P.splitPart) :
    Commute (Y : 𝔸) x := by
  let q := expUnit 𝔸 (H : 𝔸)
  have hq : R.dagger (q : 𝔸) = q := by
    change R.dagger (expUnit 𝔸 (H : 𝔸) : 𝔸) = (expUnit 𝔸 (H : 𝔸) : 𝔸)
    rw [coe_expUnit, involution_apply_exp, P.dagger_eq H H.property]
  let z := P.splitCommutator Y x
  have hz : (⨆ α, P.ambientSplitWeightSpace α) ≤
      (involutionTraceForm R.dagger z).ker := by
    refine iSup_le fun α w hw => ?_
    change involutionTraceForm R.dagger (P.splitCommutator Y x) w = 0
    rw [P.involutionTraceForm_splitCommutator]
    have hwY : P.splitCommutator Y w = α Y • w := (P.mem_ambientSplitWeightSpace.mp hw) Y
    rw [hwY, map_smul, smul_eq_mul]
    by_cases h0 : α = 0
    · simp [h0]
    by_cases hw0 : w = 0
    · simp [hw0]
    have hne : P.ambientSplitWeightSpace α ≠ ⊥ := by
      intro he
      rw [he, Submodule.mem_bot] at hw
      exact hw0 hw
    have hqw : unitConjugation q w = Real.exp (α H) • w := by
      simpa only [one_smul, one_mul] using
        unitConjugation_expUnit_of_commutator (P.mem_ambientSplitWeightSpace.mp hw H) 1
    have h := involutionTraceForm_opposite_conjugations R.dagger hq x (unitConjugation q w)
    rw [unitConjugation_eq_self hx, unitConjugation_inv_apply, hqw, map_smul, smul_eq_mul] at h
    have he : Real.exp (α H) ≠ 1 := fun he =>
      hH α h0 hne (Real.exp_injective (he.trans Real.exp_zero.symm))
    have hw' : involutionTraceForm R.dagger x w = 0 := by
      apply (mul_eq_zero.mp (show (Real.exp (α H) - 1) *
        involutionTraceForm R.dagger x w = 0 by rw [sub_mul, one_mul, ← h, sub_self])).resolve_left
      exact sub_ne_zero.mpr he
    rw [hw', mul_zero]
  have hzz := hz (show z ∈ ⨆ α, P.ambientSplitWeightSpace α by
    rw [P.ambientSplitWeightSpace_decomposition.1]
    exact Submodule.mem_top)
  have hz0 : z = 0 := by
    by_contra hn
    exact (involutionTraceForm_self_pos R.dagger_isPositive hn).ne' hzz
  exact sub_eq_zero.mp hz0

/-- Choose the regular element off the nonzero ambient weight hyperplanes
while preserving the signs of the weights nonzero at the original point. -/
def ambientRegularPair : ParabolicPair R :=
  let H := P.exists_ambientRegularElement.choose
  { P with
    regular := H
    regular_mem := H.property
    regular_spec := fun x _ hx Y hY => by
      let : NormedAlgebra ℚ 𝔸 := .restrictScalars ℚ ℝ 𝔸
      have h := (show Commute (H : 𝔸) x from hx).exp_left
      exact (P.commute_split_of_expUnit_of_weight_regular H
        P.exists_ambientRegularElement.choose_spec.1 (by rwa [coe_expUnit]) ⟨Y, hY⟩).eq }

theorem isAmbientRegular_ambientRegularPair : P.ambientRegularPair.IsAmbientRegular := by
  intro x hx Y hY
  exact P.commute_split_of_expUnit_of_weight_regular _
    P.exists_ambientRegularElement.choose_spec.1 hx ⟨Y, hY⟩

private theorem rootSpace_le_ambientSplitWeightSpace (α : Module.Dual ℝ P.splitPart) :
    P.rootSpace α ≤ P.ambientSplitWeightSpace α := by
  intro x hx
  refine P.mem_ambientSplitWeightSpace.mpr fun H => ?_
  have he := (Submodule.mem_iInf _).mp hx.2 H
  rw [LinearMap.mem_ker] at he
  exact sub_eq_zero.mp he

private theorem root_ne_zero_at_regular {α : Module.Dual ℝ P.splitPart} (hα : P.IsRoot α) :
    α P.regularElement ≠ 0 := by
  intro h
  obtain ⟨x, hx, hx0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hα.2
  have he := P.mem_ambientSplitWeightSpace.mp (P.rootSpace_le_ambientSplitWeightSpace α hx)
  have hreg := he P.regularElement
  change P.regular * x - x * P.regular = α P.regularElement • x at hreg
  rw [h, zero_smul] at hreg
  have hxreg : P.regular * x = x * P.regular := sub_eq_zero.mp hreg
  apply hα.1
  ext Y
  have hc := P.regular_spec x hx.1 hxreg Y Y.property
  have hz : α Y • x = (0 : 𝔸) := (he Y).symm.trans (sub_eq_zero.mpr hc)
  simpa only [LinearMap.zero_apply] using (smul_eq_zero.mp hz).resolve_right hx0

private theorem root_same_sign_at_ambientRegularPair {α : Module.Dual ℝ P.splitPart}
    (hα : P.IsRoot α) : 0 < α P.regularElement * α P.ambientRegularPair.regularElement := by
  have hne : P.ambientSplitWeightSpace α ≠ ⊥ := by
    intro he
    exact hα.2 (le_bot_iff.mp (he ▸ P.rootSpace_le_ambientSplitWeightSpace α))
  exact P.exists_ambientRegularElement.choose_spec.2 α hne (P.root_ne_zero_at_regular hα)

@[simp] theorem ambientRegularPair_positiveRoots :
    P.ambientRegularPair.positiveRoots = P.positiveRoots := by
  ext α
  change (P.IsRoot α ∧ 0 < α P.ambientRegularPair.regularElement) ↔
    (P.IsRoot α ∧ 0 < α P.regularElement)
  by_cases hα : P.IsRoot α
  · rcases mul_pos_iff.mp (P.root_same_sign_at_ambientRegularPair hα) with h | h
    · exact ⟨fun _ => ⟨hα, h.1⟩, fun _ => ⟨hα, h.2⟩⟩
    · exact ⟨fun hx => (not_lt_of_ge h.2.le hx.2).elim,
        fun hx => (not_lt_of_ge h.1.le hx.2).elim⟩
  · simp only [hα, false_and]

@[simp] theorem ambientRegularPair_negativeRoots :
    P.ambientRegularPair.negativeRoots = P.negativeRoots := by
  ext α
  change (P.IsRoot α ∧ α P.ambientRegularPair.regularElement < 0) ↔
    (P.IsRoot α ∧ α P.regularElement < 0)
  by_cases hα : P.IsRoot α
  · rcases mul_pos_iff.mp (P.root_same_sign_at_ambientRegularPair hα) with h | h
    · exact ⟨fun hx => (not_lt_of_ge h.2.le hx.2).elim,
        fun hx => (not_lt_of_ge h.1.le hx.2).elim⟩
    · exact ⟨fun _ => ⟨hα, h.1⟩, fun _ => ⟨hα, h.2⟩⟩
  · simp only [hα, false_and]

@[simp] theorem ambientRegularPair_nilradical : P.ambientRegularPair.nilradical = P.nilradical := by
  unfold nilradical
  rw [P.ambientRegularPair_positiveRoots]
  rfl

@[simp] theorem ambientRegularPair_oppositeNilradical :
    P.ambientRegularPair.oppositeNilradical = P.oppositeNilradical := by
  unfold oppositeNilradical
  rw [P.ambientRegularPair_negativeRoots]
  rfl

@[simp] theorem ambientRegularPair_rho : P.ambientRegularPair.rho = P.rho := by
  unfold rho
  rw [P.ambientRegularPair_positiveRoots]
  rfl

theorem isMinimalParabolicPair_ambientRegularPair (hP : IsMinimalParabolicPair P) :
    IsMinimalParabolicPair P.ambientRegularPair :=
  hP

end Langlands.RealReductive.ParabolicPair

import Langlands.Representation.RealReductive.ChamberPointRootKernel
import Langlands.Representation.RealReductive.ParabolicEvaluation
import Langlands.Representation.RealReductive.UnitaryCoefficientDerivative

/-! # Compact and split tangent directions at a regular split element -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

/-- In coordinates translated on the left by `exp (-H)`, the left compact, split,
and right compact directions span the real Lie algebra at a root-regular split
element of a minimal pair. -/
def CartanSplitTangentSpanStatement : Prop :=
  ∀ (P : ParabolicPair R), P.IsMinimal →
    ∀ H : P.splitPart, (∀ α ∈ P.positiveRoots, α H ≠ 0) →
      R.realKAlgebra.toSubmodule.map (R.adjoint ((P.splitPartExp H : G)⁻¹)).toLinearMap ⊔
        LinearMap.range P.splitLieMap ⊔ R.realKAlgebra.toSubmodule = ⊤

set_option maxHeartbeats 600000 in
theorem cartanSplitTangentSpan : CartanSplitTangentSpanStatement (R := R) := by
  intro P hmin H hH
  let k := R.realKAlgebra.toSubmodule
  let D := (R.adjoint ((P.splitPartExp H : G)⁻¹)).toLinearMap
  let V := (k.map D ⊔ LinearMap.range P.splitLieMap) ⊔ k
  let i := R.lieAlgebra.toSubmodule.subtype
  have hik : k ≤ V := le_sup_right
  have hiD : k.map D ≤ V := le_sup_left.trans le_sup_left
  have hiA : LinearMap.range P.splitLieMap ≤ V := le_sup_right.trans le_sup_left
  have hskew (Y : R.lieAlgebra) : Y - R.daggerLie Y ∈ k := by
    change Y - R.daggerLie Y ∈ R.realKAlgebra
    rw [R.mem_realKAlgebra]
    change R.dagger ((Y : 𝔸) - R.dagger Y) = -((Y : 𝔸) - R.dagger Y)
    rw [R.dagger.linear.map_sub, R.dagger.apply_apply, neg_sub]
  have hD (α : Module.Dual ℝ P.splitPart) (Y : R.lieAlgebra)
      (hY : (Y : 𝔸) ∈ P.rootSpace α) : D Y = Real.exp (-(α H)) • Y := by
    have hbr : ⁅P.splitLieMap H, Y⁆ = α H • Y :=
      Subtype.ext ((P.mem_rootSpace.mp hY).2 H)
    change R.adjoint ((P.splitPartExp H : G)⁻¹) Y = _
    rw [← Subgroup.coe_inv, ← P.splitPartExp_neg, P.coe_splitPartExp]
    change R.adjoint (R.exp (P.splitLieMap (-H))) Y = _
    rw [map_neg, ← neg_one_smul ℝ (P.splitLieMap H)]
    simpa using adjoint_exp_smul_of_lie_eq_smul hbr (-1)
  have hspan : R.lieAlgebra.toSubmodule ≤ V.map i := by
    refine P.iSup_rootSpace_eq_lieAlgebra.symm.le.trans ?_
    refine iSup_le fun α Y hY => ?_
    let X : R.lieAlgebra := ⟨Y, (P.mem_rootSpace.mp hY).1⟩
    have hX : (X : 𝔸) ∈ P.rootSpace α := hY
    have hdag : (R.daggerLie X : 𝔸) ∈ P.rootSpace (-α) := P.dagger_mem_rootSpace hX
    refine ⟨X, ?_, rfl⟩
    change X ∈ V
    by_cases hα : α = 0
    · subst α
      let Z := X + R.daggerLie X
      have hZ : (Z : 𝔸) ∈ P.splitPart := by
        refine hmin _ Z.property ?_ (fun U hU => ?_)
        · change R.dagger ((X : 𝔸) + R.dagger X) = (X : 𝔸) + R.dagger X
          rw [R.dagger.apply_add, R.dagger.apply_apply, add_comm]
        · have hx : Commute U (X : 𝔸) := sub_eq_zero.mp (by
            simpa using (P.mem_rootSpace.mp hX).2 ⟨U, hU⟩)
          have hd : Commute U (R.dagger (X : 𝔸)) := sub_eq_zero.mp (by
            simpa using (P.mem_rootSpace.mp hdag).2 ⟨U, hU⟩)
          exact hx.add_right hd
      have hZV : Z ∈ V := hiA ⟨⟨Z, hZ⟩, rfl⟩
      have htwo : Z + (X - R.daggerLie X) = (2 : ℝ) • X := by
        rw [two_smul]
        dsimp only [Z]
        abel
      have hs := V.smul_mem (2 : ℝ)⁻¹ (htwo ▸ V.add_mem hZV (hik (hskew X)))
      simpa only [smul_smul, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] using hs
    · by_cases hr : P.rootSpace α = ⊥
      · have hzero : X = 0 := Subtype.ext ((Submodule.mem_bot ℝ).mp (hr ▸ hX))
        rw [hzero]
        exact V.zero_mem
      have hr' : P.IsRoot α := ⟨hα, hr⟩
      have hne : α H ≠ 0 := by
        rcases lt_or_gt_of_ne (P.isRoot_apply_regularElement_ne_zero hr') with hn | hp
        · simpa only [LinearMap.neg_apply, neg_ne_zero] using
            hH (-α) ⟨P.isRoot_neg hr', by simpa using neg_pos.mpr hn⟩
        · exact hH α ⟨hr', hp⟩
      have hDneg : D (R.daggerLie X) = Real.exp (α H) • R.daggerLie X := by
        simpa only [LinearMap.neg_apply, neg_neg] using hD (-α) (R.daggerLie X) hdag
      let c := Real.exp (-(α H)) - Real.exp (α H)
      have hc : c ≠ 0 := by
        intro hz
        have he := Real.exp_injective (sub_eq_zero.mp hz)
        exact hne (by linarith)
      have he :
          D (X - R.daggerLie X) - Real.exp (α H) • (X - R.daggerLie X) = c • X := by
        rw [map_sub, hD α X hX, hDneg, smul_sub, sub_smul]
        abel
      have hmem : c • X ∈ V := he ▸ V.sub_mem (hiD ⟨_, hskew X, rfl⟩)
        (V.smul_mem _ (hik (hskew X)))
      simpa only [smul_smul, inv_mul_cancel₀ hc, one_smul] using V.smul_mem c⁻¹ hmem
  change V = ⊤
  apply top_unique
  intro X _
  obtain ⟨Y, hY, he⟩ := hspan X.property
  exact (Subtype.ext he : Y = X) ▸ hY

end Langlands.RealReductive.ParabolicPair

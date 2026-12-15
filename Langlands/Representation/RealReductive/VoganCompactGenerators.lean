import Langlands.Representation.RealReductive.VoganRootMultiples
import Langlands.Representation.RealReductive.ChamberPointRootKernel

/-! # Compact generators from the reduced restricted roots -/

noncomputable section
set_option autoImplicit false
namespace Langlands.RealReductive.ParabolicPair
attribute [local instance 100] LieRing.ofAssociativeRing
universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R)

/-- Compact generators tested by the reduced-root conditions. -/
def reducedGenerators : Set R.realKAlgebra :=
  {X | ∃ α, P.IsReducedRoot α ∧ ∃ D : VoganRealRootTriple P α, X = D.compactGenerator}

/-- A spanning set for the compact algebra, allowing one bracket of reduced generators. -/
def compactGenerators : Set R.realKAlgebra :=
  {X | ((X : R.lieAlgebra) : A) ∈ P.rootSpace 0 ∨ X ∈ P.reducedGenerators ∨
    ∃ Y ∈ P.reducedGenerators, ∃ Z ∈ P.reducedGenerators, X = ⁅Y,Z⁆}

private def compactSum : R.lieAlgebra →ₗ[ℝ] R.realKAlgebra :=
  (LinearMap.id + R.lieCartan).codRestrict _ (fun X => CoefficientShift.add_lieCartan_mem_realKAlgebra X)

private theorem compactSum_zeroWeight {Y : R.lieAlgebra} (hY : (Y : A) ∈ P.rootSpace 0) :
    compactSum Y ∈ P.compactGenerators := by
  have h := CoefficientShift.lieCartan_mem_rootSpace P hY
  rw [neg_zero] at h
  exact Or.inl ((P.rootSpace 0).add_mem hY h)

private theorem compactSum_reduced (hp : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    (ha : P.IsReducedRoot α) {Y : R.lieAlgebra} (hY : (Y : A) ∈ P.rootSpace α) :
    compactSum Y ∈ Submodule.span ℝ P.reducedGenerators := by
  by_cases hn : (Y : A) = 0
  · rw [show Y = 0 from Subtype.ext hn,map_zero]
    exact zero_mem _
  obtain ⟨D,r,hr,he⟩ := P.exists_rootTriple_smul hp ha.1.1 hY hn
  have h : compactSum D.positive ∈ Submodule.span ℝ P.reducedGenerators :=
    Submodule.subset_span ⟨α,ha,D,rfl⟩
  rw [he,map_smul] at h
  simpa only [inv_smul_smul₀ hr.ne'] using (Submodule.span ℝ P.reducedGenerators).smul_mem r⁻¹ h

private theorem bracket_mem {X Y : R.realKAlgebra} (hX : X ∈ Submodule.span ℝ P.reducedGenerators)
    (hY : Y ∈ Submodule.span ℝ P.reducedGenerators) : ⁅X,Y⁆ ∈ Submodule.span ℝ P.compactGenerators := by
  induction hX using Submodule.span_induction with
  | zero => rw [zero_lie]; exact zero_mem _
  | add _ _ _ _ hx hy => rw [add_lie]; exact add_mem hx hy
  | smul r _ _ hx => rw [smul_lie]; exact Submodule.smul_mem _ _ hx
  | mem X hX =>
    induction hY using Submodule.span_induction with
    | zero => rw [lie_zero]; exact zero_mem _
    | add _ _ _ _ hx hy => rw [lie_add]; exact add_mem hx hy
    | smul r _ _ hy => rw [lie_smul]; exact Submodule.smul_mem _ _ hy
    | mem Y hY => exact Submodule.subset_span (Or.inr (Or.inr ⟨X,hX,Y,hY,rfl⟩))

private theorem compactSum_bracket (X Y : R.lieAlgebra) :
    ⁅compactSum X,compactSum Y⁆ = compactSum ⁅X,Y⁆ + compactSum ⁅X,R.lieCartan Y⁆ := by
  have he (Z : R.lieAlgebra) : R.lieCartan ⁅X,Z⁆ = ⁅R.lieCartan X,R.lieCartan Z⁆ := by
    change -R.daggerLie ⁅X,Z⁆ = ⁅-R.daggerLie X,-R.daggerLie Z⁆
    rw [R.daggerLie_lie,neg_lie,lie_neg,neg_neg,lie_skew]
  have hi : R.lieCartan (R.lieCartan Y) = Y := by
    apply Subtype.ext
    simp only [RealReductiveGroup.coe_lieCartan,map_neg,R.dagger.apply_apply,neg_neg]
  apply Subtype.ext
  change ⁅X + R.lieCartan X,Y + R.lieCartan Y⁆ = ⁅X,Y⁆ + R.lieCartan ⁅X,Y⁆ +
    (⁅X,R.lieCartan Y⁆ + R.lieCartan ⁅X,R.lieCartan Y⁆)
  rw [he,he,hi,add_lie,lie_add,lie_add]
  abel

private theorem compactSum_mem (hp : P.IsMinimal) {α : Module.Dual ℝ P.splitPart}
    {Y : R.lieAlgebra} (hY : (Y : A) ∈ P.rootSpace α) :
    compactSum Y ∈ Submodule.span ℝ P.compactGenerators := by
  by_cases hn : (Y : A) = 0
  · rw [show Y = 0 from Subtype.ext hn,map_zero]
    exact zero_mem _
  by_cases ha : α = 0
  · subst α
    exact Submodule.subset_span (P.compactSum_zeroWeight hY)
  have hr : P.IsRoot α := ⟨ha,fun he => by rw [he,Submodule.mem_bot] at hY; exact hn hY⟩
  by_cases hh : P.IsRoot ((1/2 : ℝ) • α)
  · let β := (1/2 : ℝ) • α
    have he : (2 : ℝ) • β = α := by unfold β; rw [smul_smul]; norm_num
    have hb : P.IsReducedRoot β := P.reduced_of_double_root hp hh (by rw [he]; exact hr)
    obtain ⟨E,F,hE,hF,rfl⟩ := P.double_root_bracket hp hh (Y := Y) (by rw [he]; exact hY)
    have h := P.bracket_mem (P.compactSum_reduced hp hb hE) (P.compactSum_reduced hp hb hF)
    rw [compactSum_bracket] at h
    have h0 := P.lie_mem_rootSpace hE (CoefficientShift.lieCartan_mem_rootSpace P hF)
    rw [add_neg_cancel] at h0
    exact (Submodule.add_mem_iff_left _ (Submodule.subset_span
      (P.compactSum_zeroWeight (Y := ⁅E,R.lieCartan F⁆) h0))).mp h
  · exact Submodule.span_mono (show P.reducedGenerators ⊆ P.compactGenerators from
      fun _ h => Or.inr (Or.inl h)) (P.compactSum_reduced hp ⟨hr,hh⟩ hY)

theorem span_compactGenerators (hp : P.IsMinimal) : Submodule.span ℝ P.compactGenerators = ⊤ := by
  let W := Submodule.span ℝ P.compactGenerators
  have h : R.lieAlgebra.toSubmodule ≤ (W.comap compactSum).map R.lieAlgebra.toSubmodule.subtype := by
    refine P.iSup_rootSpace_eq_lieAlgebra.ge.trans ?_
    refine iSup_le fun α Y hY => ?_
    let Z : R.lieAlgebra := ⟨Y,(P.mem_rootSpace.mp hY).1⟩
    exact ⟨Z,P.compactSum_mem hp (Y := Z) hY,rfl⟩
  apply top_unique
  intro X _
  obtain ⟨Z,hZ,he⟩ := h (X : R.lieAlgebra).property
  have hz : Z = (X : R.lieAlgebra) := Subtype.ext he
  have hx : compactSum (X : R.lieAlgebra) = (2 : ℝ) • X := by
    apply Subtype.ext
    change (X : R.lieAlgebra) + R.lieCartan X = (2 : ℝ) • (X : R.lieAlgebra)
    rw [R.mem_realKAlgebra_iff_lieCartan.mp X.2,two_smul]
  change compactSum Z ∈ W at hZ
  rw [hz,hx] at hZ
  simpa only [inv_smul_smul₀ (by norm_num : (2 : ℝ) ≠ 0)] using W.smul_mem (2 : ℝ)⁻¹ hZ

end Langlands.RealReductive.ParabolicPair

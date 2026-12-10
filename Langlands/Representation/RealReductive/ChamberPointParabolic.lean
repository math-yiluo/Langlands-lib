import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive

/-! # Parabolic pairs determined by points of a minimal split component -/

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ : ParabolicPair R)

private def centralSplitPartAt (H₀ : P₀.splitPart) : Submodule ℝ 𝔸 where
  carrier := {X ∈ P₀.splitPart | ∀ Y ∈ R.lieAlgebra, Commute (H₀ : 𝔸) Y → Commute X Y}
  zero_mem' := ⟨P₀.splitPart.zero_mem, fun Y _ _ => Commute.zero_left Y⟩
  add_mem' hX hZ := ⟨P₀.splitPart.add_mem hX.1 hZ.1,
    fun Y hY hc => (hX.2 Y hY hc).add_left (hZ.2 Y hY hc)⟩
  smul_mem' r _ hX := ⟨P₀.splitPart.smul_mem r hX.1, fun Y hY hc => (hX.2 Y hY hc).smul_left r⟩

/-- Take the regular element to be the given split point, and the split part to be
the dagger-fixed centre of its centralizer in the Lie algebra. -/
def chamberPointParabolic (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart) : ParabolicPair R where
  splitPart := P₀.centralSplitPartAt H₀
  splitPart_le _ hX := P₀.splitPart_le hX.1
  dagger_eq X hX := P₀.dagger_eq X hX.1
  commute X hX Y hY := P₀.commute X hX.1 Y hY.1
  mem_splitPart X hX hdag hcentre := by
    change X ∈ P₀.splitPart ∧ _
    have hc (Y : 𝔸) (hY : Y ∈ R.lieAlgebra) (h : Commute (H₀ : 𝔸) Y) : Commute X Y :=
      hcentre Y hY fun A hA => hA.2 Y hY h
    refine ⟨hmin X hX hdag ?_, hc⟩
    intro A hA
    exact (hc A (P₀.splitPart_le hA) (P₀.commute _ H₀.property _ hA)).symm
  regular := H₀
  regular_mem := ⟨H₀.property, fun _ _ h => h⟩
  regular_spec Y hY hc A hA := hA.2 Y hY hc

variable {P₀}

theorem chamberPointParabolic_splitPart_le (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart) :
    (P₀.chamberPointParabolic hmin H₀).splitPart ≤ P₀.splitPart :=
  fun _ hX => hX.1

theorem mem_chamberPointParabolic_splitPart (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart) {X : 𝔸} :
    X ∈ (P₀.chamberPointParabolic hmin H₀).splitPart ↔
      X ∈ P₀.splitPart ∧ ∀ Y ∈ R.lieAlgebra, Commute (H₀ : 𝔸) Y → Commute X Y :=
  Iff.rfl

/-- Each positive root of the minimal split component restricts either to zero or to a
positive root of the pair determined by a closed-chamber point. -/
theorem restrict_positiveRoot_chamberPoint {H₀ : P₀.splitPart} (hmin : P₀.IsMinimal)
    (hH₀ : ∀ α ∈ P₀.positiveRoots, 0 ≤ α H₀)
    {α : Module.Dual ℝ P₀.splitPart} (hα : α ∈ P₀.positiveRoots) :
    let P := P₀.chamberPointParabolic hmin H₀
    let β := α.comp (Submodule.inclusion (P₀.chamberPointParabolic_splitPart_le hmin H₀))
    (α H₀ = 0 ∧ β = 0) ∨ (0 < α H₀ ∧ β ∈ P.positiveRoots) := by
  let P := P₀.chamberPointParabolic hmin H₀
  let ι := Submodule.inclusion (P₀.chamberPointParabolic_splitPart_le hmin H₀)
  let β := α.comp ι
  change (α H₀ = 0 ∧ β = 0) ∨ (0 < α H₀ ∧ β ∈ P.positiveRoots)
  obtain ⟨Y, hY, hYne⟩ := (P₀.rootSpace α).ne_bot_iff.mp hα.1.2
  obtain ⟨hYg, hYα⟩ := P₀.mem_rootSpace.mp hY
  rcases (hH₀ α hα).eq_or_lt with hz | hpos
  · refine Or.inl ⟨hz.symm, LinearMap.ext fun X => ?_⟩
    have hc : Commute (H₀ : 𝔸) Y :=
      sub_eq_zero.mp (by simpa [hz.symm] using hYα H₀)
    have hX := ((mem_chamberPointParabolic_splitPart hmin H₀).mp X.property).2 Y hYg hc
    have hsmul : α (ι X) • Y = 0 := by
      rw [← hYα (ι X)]
      exact sub_eq_zero.mpr hX
    exact (smul_eq_zero.mp hsmul).resolve_right hYne
  · refine Or.inr ⟨hpos, ⟨⟨?_, ?_⟩, hpos⟩⟩
    · intro he
      exact hpos.ne' (congrFun (congrArg DFunLike.coe he) P.regularElement)
    · exact (P.rootSpace β).ne_bot_iff.mpr ⟨Y,
        P.mem_rootSpace.mpr ⟨hYg, fun X => hYα (ι X)⟩, hYne⟩

/-- A closed-chamber point of a minimal pair determines a parabolic pair whose
open split chamber maps into that closed chamber. -/
def ChamberPointParabolicStatement : Prop :=
  ∀ (P₀ : ParabolicPair R) (hmin : P₀.IsMinimal) (H₀ : P₀.splitPart),
    (∀ α ∈ P₀.positiveRoots, 0 ≤ α H₀) →
    let P := P₀.chamberPointParabolic hmin H₀
    ∀ H : P.splitPart, (∀ β ∈ P.positiveRoots, 0 < β H) →
      ∀ α ∈ P₀.positiveRoots,
        0 ≤ α (Submodule.inclusion (P₀.chamberPointParabolic_splitPart_le hmin H₀) H)

theorem chamberPointParabolic_open_to_closed : ChamberPointParabolicStatement (R := R) := by
  intro P₀ hmin H₀ hH₀ P H hH α hα
  rcases restrict_positiveRoot_chamberPoint hmin hH₀ hα with ⟨_, hz⟩ | ⟨_, hpos⟩
  · exact le_of_eq (congrFun (congrArg DFunLike.coe hz.symm) H)
  · exact (hH _ hpos).le

end Langlands.RealReductive.ParabolicPair

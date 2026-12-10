import Langlands.Representation.RealReductive.MinimalParabolicRhoPositive
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # A minimal pair of the zero Levi -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P₀ P : ParabolicPair R)

theorem mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero {X : 𝔸} :
    X ∈ P.zeroLevi.lieAlgebra ↔ X ∈ P.leviLie ∧ P.splitProj X = 0 := by
  rw [P.mem_zeroLevi_lieAlgebra]
  constructor
  · rintro ⟨hX, hz⟩
    have hc := (P.mem_zeroLeviLieAlgebra ⟨X, hX⟩).mp hz
    refine ⟨⟨hX, fun H hH => (hc H hH).1⟩, ?_⟩
    let H := P.splitProj X
    have hH : H ∈ P.splitPart := P.splitProj_mem X
    have horth : involutionTraceForm R.dagger X H = 0 := by
      rw [involutionTraceForm_comm, P.involutionTraceForm_of_split X hH, (hc H hH).2, mul_zero]
    have hzero := P.involutionTraceForm_sub_splitProj X hH
    change involutionTraceForm R.dagger (X - H) H = 0 at hzero
    rw [map_sub, LinearMap.sub_apply, horth, zero_sub, neg_eq_zero] at hzero
    exact eq_zero_of_involutionTraceForm_self R hzero
  · rintro ⟨hX, hp⟩
    simpa [hp] using P.sub_splitProj_mem_zeroLeviLieAlgebra hX

private theorem sub_splitProj_mem (hle : P.splitPart ≤ P₀.splitPart)
    {X : 𝔸} (hX : X ∈ P₀.splitPart) :
    X - P.splitProj X ∈ P₀.splitPart ⊓ LinearMap.ker P.splitProj := by
  refine ⟨P₀.splitPart.sub_mem hX (hle (P.splitProj_mem X)), LinearMap.mem_ker.mpr ?_⟩
  rw [map_sub, P.splitProj_of_mem (P.splitProj_mem X), sub_self]

private theorem zeroLeviSplit_le (hle : P.splitPart ≤ P₀.splitPart) :
    P₀.splitPart ⊓ LinearMap.ker P.splitProj ≤ P.zeroLevi.lieAlgebra.toSubmodule := by
  intro X hX
  exact P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mpr
    ⟨⟨P₀.splitPart_le hX.1, fun H hH => P₀.commute X hX.1 H (hle hH)⟩, hX.2⟩

private theorem commute_of_sub_splitProj {X Y : 𝔸} (hY : Y ∈ P.leviLie)
    (hc : Commute (X - P.splitProj X) Y) : Commute X Y := by
  have hp := (hY.2 _ (P.splitProj_mem X)).symm
  simpa only [sub_add_cancel] using hc.add_left hp

private theorem mem_zeroLeviSplit_of_commute (hmin : P₀.IsMinimal)
    (hle : P.splitPart ≤ P₀.splitPart) {X : 𝔸} (hX : X ∈ P.zeroLevi.lieAlgebra)
    (hd : R.dagger X = X)
    (hc : ∀ H ∈ P₀.splitPart ⊓ LinearMap.ker P.splitProj, Commute H X) :
    X ∈ P₀.splitPart ⊓ LinearMap.ker P.splitProj := by
  obtain ⟨hXl, hXp⟩ := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hX
  refine ⟨hmin X hXl.1 hd (fun H hH => ?_), hXp⟩
  exact P.commute_of_sub_splitProj hXl (hc _ (sub_splitProj_mem P₀ P hle hH))

/-- A minimal pair in the zero Levi, obtained by projecting the minimal split
component and its regular element along the split component of `P`. -/
def zeroLeviMinimalPair (hmin : P₀.IsMinimal) (hle : P.splitPart ≤ P₀.splitPart) :
    ParabolicPair P.zeroLevi where
  splitPart := P₀.splitPart ⊓ LinearMap.ker P.splitProj
  splitPart_le := zeroLeviSplit_le P₀ P hle
  dagger_eq X hX := P₀.dagger_eq X hX.1
  commute X hX Y hY := P₀.commute X hX.1 Y hY.1
  mem_splitPart X hX hdag hcentre := by
    refine mem_zeroLeviSplit_of_commute P₀ P hmin hle hX hdag fun H hH => ?_
    exact (hcentre H (zeroLeviSplit_le P₀ P hle hH)
      (fun Z hZ => P₀.commute Z hZ.1 H hH.1)).symm
  regular := P₀.regular - P.splitProj P₀.regular
  regular_mem := sub_splitProj_mem P₀ P hle P₀.regular_mem
  regular_spec Y hY hc H hH := by
    have hYl := (P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hY).1
    exact P₀.regular_spec Y hYl.1 (P.commute_of_sub_splitProj hYl hc) H hH.1

theorem zeroLeviMinimalPair_isMinimal (hmin : P₀.IsMinimal) (hle : P.splitPart ≤ P₀.splitPart) :
    (P₀.zeroLeviMinimalPair P hmin hle).IsMinimal :=
  fun _ hX hd hc => mem_zeroLeviSplit_of_commute P₀ P hmin hle hX hd hc

/-- Projection from the minimal split component to the split component of the
minimal pair in the zero Levi. -/
def zeroLeviSplitProjection (hmin : P₀.IsMinimal) (hle : P.splitPart ≤ P₀.splitPart) :
    P₀.splitPart →ₗ[ℝ] (P₀.zeroLeviMinimalPair P hmin hle).splitPart :=
  (P₀.splitPart.subtype - P.splitProj.comp P₀.splitPart.subtype).codRestrict _
    (fun X => sub_splitProj_mem P₀ P hle X.property)

private theorem zeroLeviSplitProjection_of_mem (hmin : P₀.IsMinimal)
    (hle : P.splitPart ≤ P₀.splitPart) (H : (P₀.zeroLeviMinimalPair P hmin hle).splitPart) :
    P₀.zeroLeviSplitProjection P hmin hle ⟨H, H.property.1⟩ = H := by
  apply Subtype.ext
  change (H : 𝔸) - P.splitProj H = H
  rw [LinearMap.mem_ker.mp H.property.2, sub_zero]

private theorem zeroLeviSplitProjection_vanishes (hmin : P₀.IsMinimal)
    (hle : P.splitPart ≤ P₀.splitPart) (H : P.splitPart) :
    P₀.zeroLeviSplitProjection P hmin hle (Submodule.inclusion hle H) = 0 := by
  apply Subtype.ext
  change (H : 𝔸) - P.splitProj H = 0
  rw [P.splitProj_of_mem H.property, sub_self]

private theorem commute_of_rootSpace_vanishing {α : Module.Dual ℝ P₀.splitPart}
    (hle : P.splitPart ≤ P₀.splitPart)
    (hα : α (Submodule.inclusion hle P.regularElement) = 0)
    {X : 𝔸} (hX : X ∈ P₀.rootSpace α) :
    ∀ H ∈ P.splitPart, Commute H X := by
  obtain ⟨hXg, hXα⟩ := P₀.mem_rootSpace.mp hX
  apply P.regular_spec X hXg
  apply sub_eq_zero.mp
  have he := hXα (Submodule.inclusion hle P.regularElement)
  rw [hα, zero_smul] at he
  simpa only [Submodule.coe_inclusion, regularElement] using he

private theorem traceForm_eq_zero_of_mem_rootSpace {α : Module.Dual ℝ P₀.splitPart}
    (hα : α ≠ 0) {X : 𝔸} (hX : X ∈ P₀.rootSpace α) (H : P₀.splitPart) :
    traceForm X H = 0 := by
  obtain ⟨T, hT⟩ : ∃ T : P₀.splitPart, α T ≠ 0 := by
    by_contra! h
    exact hα (LinearMap.ext h)
  have htrace : α T * traceForm X H = 0 := calc
    _ = traceForm (α T • X) H := (traceForm_smul_left _ _ _).symm
    _ = traceForm ((H : 𝔸) * T - T * H) X := by
      rw [← (P₀.mem_rootSpace.mp hX).2 T, traceForm_comm,
        ← traceForm_commutator_left]
    _ = 0 := by
      rw [P₀.commute H H.property T T.property, sub_self]
      simp [traceForm]
  exact (mul_eq_zero.mp htrace).resolve_left hT

/-- Lifting a nonzero form along the split projection gives the same root space
in the ambient algebra. -/
theorem rootSpace_zeroLeviMinimalPair (hmin : P₀.IsMinimal)
    (hle : P.splitPart ≤ P₀.splitPart)
    {β : Module.Dual ℝ (P₀.zeroLeviMinimalPair P hmin hle).splitPart} (hβ : β ≠ 0) :
    (P₀.zeroLeviMinimalPair P hmin hle).rootSpace β =
      P₀.rootSpace (β.comp (P₀.zeroLeviSplitProjection P hmin hle)) := by
  let Q := P₀.zeroLeviMinimalPair P hmin hle
  let π := P₀.zeroLeviSplitProjection P hmin hle
  let α := β.comp π
  change Q.rootSpace β = P₀.rootSpace α
  ext X
  constructor
  · intro hX
    obtain ⟨hXm, hXβ⟩ := Q.mem_rootSpace.mp hX
    obtain ⟨hXl, _⟩ := P.mem_zeroLevi_lieAlgebra_iff_splitProj_eq_zero.mp hXm
    refine P₀.mem_rootSpace.mpr ⟨hXl.1, fun H => ?_⟩
    have hc := hXl.2 _ (P.splitProj_mem (H : 𝔸))
    change (H : 𝔸) * X - X * H = β (π H) • X
    rw [← hXβ (π H)]
    change (H : 𝔸) * X - X * H =
      ((H : 𝔸) - P.splitProj H) * X - X * ((H : 𝔸) - P.splitProj H)
    rw [sub_mul, mul_sub, hc]
    abel
  · intro hX
    have hα : α ≠ 0 := by
      intro hz
      apply hβ
      ext H
      have he := DFunLike.congr_fun hz (⟨H, H.property.1⟩ : P₀.splitPart)
      simpa only [α, LinearMap.comp_apply, π, zeroLeviSplitProjection_of_mem,
        LinearMap.zero_apply] using he
    have hXg := (P₀.mem_rootSpace.mp hX).1
    have hc := P₀.commute_of_rootSpace_vanishing P hle (α := α)
      (by simp only [α, LinearMap.comp_apply, π, zeroLeviSplitProjection_vanishes, map_zero]) hX
    have hXm : X ∈ P.zeroLevi.lieAlgebra := (P.mem_zeroLevi_lieAlgebra).mpr
      ⟨hXg, (P.mem_zeroLeviLieAlgebra ⟨X, hXg⟩).mpr fun H hH =>
        ⟨(hc H hH).symm.eq, P₀.traceForm_eq_zero_of_mem_rootSpace hα hX ⟨H, hle hH⟩⟩⟩
    refine Q.mem_rootSpace.mpr ⟨hXm, fun H => ?_⟩
    have he := (P₀.mem_rootSpace.mp hX).2 ⟨H, H.property.1⟩
    simpa only [α, LinearMap.comp_apply, π, zeroLeviSplitProjection_of_mem] using he

/-- The positive roots of the zero Levi lift to exactly the positive roots of
the minimal pair that vanish on the regular element of the larger parabolic. -/
def ZeroLeviMinimalPositiveRootsStatement : Prop :=
  ∀ (P₀ P : ParabolicPair R) (hmin : P₀.IsMinimal) (hle : P.splitPart ≤ P₀.splitPart)
    (α : Module.Dual ℝ P₀.splitPart),
    (α ∈ P₀.positiveRoots ∧ α (Submodule.inclusion hle P.regularElement) = 0) ↔
      ∃ β ∈ (P₀.zeroLeviMinimalPair P hmin hle).positiveRoots,
        β.comp (P₀.zeroLeviSplitProjection P hmin hle) = α

theorem zeroLeviMinimalPositiveRoots : ZeroLeviMinimalPositiveRootsStatement (R := R) := by
  intro P₀ P hmin hle α
  let Q := P₀.zeroLeviMinimalPair P hmin hle
  let π := P₀.zeroLeviSplitProjection P hmin hle
  have hreg : π P₀.regularElement = Q.regularElement := rfl
  constructor
  · rintro ⟨hα, hz⟩
    obtain ⟨X, hX, hXne⟩ := (P₀.rootSpace α).ne_bot_iff.mp hα.1.2
    have hc := P₀.commute_of_rootSpace_vanishing P hle hz hX
    have hzero (H : P.splitPart) : α (Submodule.inclusion hle H) = 0 := by
      have he := (P₀.mem_rootSpace.mp hX).2 (Submodule.inclusion hle H)
      change (H : 𝔸) * X - X * H = _ at he
      rw [hc _ H.property, sub_self] at he
      exact (smul_eq_zero.mp he.symm).resolve_right hXne
    let β := α.comp (Submodule.inclusion (show Q.splitPart ≤ P₀.splitPart from inf_le_left))
    have he : β.comp π = α := by
      ext H
      let Z : P.splitPart := ⟨P.splitProj H, P.splitProj_mem H⟩
      change α (H - Submodule.inclusion hle Z) = α H
      rw [map_sub, hzero Z, sub_zero]
    have hβ : β ≠ 0 := by
      intro hβ
      exact hα.1.1 (by simpa [hβ] using he.symm)
    have hβspace := P₀.rootSpace_zeroLeviMinimalPair P hmin hle hβ
    change Q.rootSpace β = P₀.rootSpace (β.comp π) at hβspace
    rw [he] at hβspace
    refine ⟨β, ⟨⟨hβ, hβspace ▸ hα.1.2⟩, ?_⟩, he⟩
    rw [← hreg, ← LinearMap.comp_apply, he]
    exact hα.2
  · rintro ⟨β, hβ, rfl⟩
    have hpos : 0 < (β.comp π) P₀.regularElement := hβ.2
    refine ⟨⟨⟨?_, ?_⟩, hpos⟩, ?_⟩
    · intro hz
      exact hpos.ne' (DFunLike.congr_fun hz P₀.regularElement)
    · rw [← P₀.rootSpace_zeroLeviMinimalPair P hmin hle hβ.1.1]
      exact hβ.1.2
    · simp only [LinearMap.comp_apply, zeroLeviSplitProjection_vanishes, map_zero]

end Langlands.RealReductive.ParabolicPair

import Langlands.Representation.RealReductive.MinimalParabolicRefinement
import Langlands.Representation.RealReductive.ZeroLeviLieAlgebraProof

/-! # The minimal pair on the Levi of a refined parabolic -/

noncomputable section

namespace Langlands.RealReductive.ParabolicPair

open Langlands.LinearLieGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P S : ParabolicPair R}

private theorem sub_splitProj_mem_inf_ker (hincl : P.splitPart ≤ S.splitPart)
    {X : 𝔸} (hX : X ∈ S.splitPart) : X - P.splitProj X ∈ S.splitPart ⊓ LinearMap.ker P.splitProj := by
  refine ⟨S.splitPart.sub_mem hX (hincl (P.splitProj_mem X)), ?_⟩
  exact LinearMap.mem_ker.mpr (by rw [map_sub, P.splitProj_of_mem (P.splitProj_mem X), sub_self])

private theorem selfAdjoint_mem_splitProj_ker_iff {X : 𝔸} (hX : R.dagger X = X) :
    X ∈ LinearMap.ker P.splitProj ↔ ∀ H ∈ P.splitPart, traceForm X H = 0 := by
  have htrace (H : 𝔸) (hH : H ∈ P.splitPart) :
      involutionTraceForm R.dagger X H = traceForm X H + traceForm X H := by
    rw [involutionTraceForm_apply, hX, P.dagger_eq H hH]
    change traceForm X H + traceForm H X = _
    rw [traceForm_comm H X]
  constructor
  · intro h H hH
    have hz := P.involutionTraceForm_sub_splitProj X hH
    rw [LinearMap.mem_ker.mp h, sub_zero, htrace H hH] at hz
    linarith
  · intro h
    apply LinearMap.mem_ker.mpr
    refine Submodule.projection_apply_of_mem_right (isCompl_orthogonal_involutionTraceForm R _) ?_
    rw [LinearMap.BilinForm.mem_orthogonal_iff]
    intro H hH
    rw [involutionTraceForm_comm, htrace H hH, h H hH, zero_add]

private theorem inf_ker_le_zeroLevi_lieAlgebra (hincl : P.splitPart ≤ S.splitPart) :
    S.splitPart ⊓ LinearMap.ker P.splitProj ≤ P.zeroLevi.lieAlgebra.toSubmodule := by
  intro X hX
  exact P.mem_zeroLevi_lieAlgebra.mpr ⟨S.splitPart_le hX.1,
    (P.mem_zeroLeviLieAlgebra _).mpr fun H hH => ⟨S.commute X hX.1 H (hincl hH),
      (selfAdjoint_mem_splitProj_ker_iff (P := P) (S.dagger_eq X hX.1)).mp hX.2 H hH⟩⟩

private theorem mem_inf_ker_of_commute (hmin : S.IsMinimal) (hincl : P.splitPart ≤ S.splitPart)
    {X : 𝔸} (hX : X ∈ P.zeroLevi.lieAlgebra) (hd : P.zeroLevi.dagger X = X)
    (hc : ∀ H ∈ S.splitPart ⊓ LinearMap.ker P.splitProj, H * X = X * H) :
    X ∈ S.splitPart ⊓ LinearMap.ker P.splitProj := by
  obtain ⟨hR, hM⟩ := P.mem_zeroLevi_lieAlgebra.mp hX
  have hcentral := (P.mem_zeroLeviLieAlgebra _).mp hM
  refine ⟨hmin X hR hd (fun H hH => ?_), (selfAdjoint_mem_splitProj_ker_iff (P := P) hd).mpr
    (fun H hH => (hcentral H hH).2)⟩
  have he := hc (H - P.splitProj H) (sub_splitProj_mem_inf_ker hincl hH)
  rw [sub_mul, mul_sub, (hcentral _ (P.splitProj_mem H)).1] at he
  exact sub_left_inj.mp he

/-- A minimal refinement induces a parabolic pair on the zero Levi. Its split
part is complementary to the original split part in the refined split part. -/
def zeroLeviRefinement (h : P.IsMinimalRefinement S) : ParabolicPair P.zeroLevi where
  splitPart := S.splitPart ⊓ LinearMap.ker P.splitProj
  splitPart_le := inf_ker_le_zeroLevi_lieAlgebra h.2.1
  dagger_eq X hX := S.dagger_eq X hX.1
  commute X hX Y hY := S.commute X hX.1 Y hY.1
  mem_splitPart X hX hd hc := mem_inf_ker_of_commute h.1 h.2.1 hX hd fun H hH =>
    (hc H (inf_ker_le_zeroLevi_lieAlgebra h.2.1 hH) fun K hK => S.commute K hK.1 H hH.1).symm
  regular := S.regular - P.splitProj S.regular
  regular_mem := sub_splitProj_mem_inf_ker h.2.1 S.regular_mem
  regular_spec Y hY hc H hH := by
    obtain ⟨hR, hM⟩ := P.mem_zeroLevi_lieAlgebra.mp hY
    have he := ((P.mem_zeroLeviLieAlgebra _).mp hM _ (P.splitProj_mem S.regular)).1
    rw [sub_mul, mul_sub, he] at hc
    exact S.regular_spec Y hR (sub_left_inj.mp hc) H hH.1

theorem isMinimal_zeroLeviRefinement (h : P.IsMinimalRefinement S) :
    (zeroLeviRefinement h).IsMinimal :=
  fun _ hX hd hc => mem_inf_ker_of_commute h.1 h.2.1 hX hd hc

/-- Together the original split part and the Levi split part give the full
split part of the minimal refinement. -/
theorem splitPart_sup_zeroLeviRefinement (h : P.IsMinimalRefinement S) :
    P.splitPart ⊔ (zeroLeviRefinement h).splitPart = S.splitPart := by
  refine le_antisymm (sup_le h.2.1 inf_le_left) fun X hX => ?_
  exact Submodule.mem_sup.mpr ⟨P.splitProj X, P.splitProj_mem X,
    X - P.splitProj X, sub_splitProj_mem_inf_ker h.2.1 hX, add_sub_cancel _ _⟩

/-- The two split parts in the Levi decomposition are disjoint. -/
theorem disjoint_splitPart_zeroLeviRefinement (h : P.IsMinimalRefinement S) :
    Disjoint P.splitPart (zeroLeviRefinement h).splitPart :=
  Submodule.disjoint_def.mpr fun _ hX hM =>
    (P.splitProj_of_mem hX).symm.trans (LinearMap.mem_ker.mp hM.2)

end Langlands.RealReductive.ParabolicPair

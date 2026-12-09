import Langlands.Algebra.NilpotentRankSlice
import Langlands.Geometry.Manifold.GroupAdjointDifferential
import Langlands.Geometry.Manifold.SmoothConjugationSplitting

/-!
# Local adjoint coordinates at a transverse slice

The adjoint action on an affine normal slice gives a local product chart.
Its derivative at the origin is the orbit-plus-normal isomorphism.
-/

noncomputable section

open Filter Module Set Topology TopologicalSpace
open scoped Manifold ContDiff
open Langlands.Algebra

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Geometry.Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [CompleteSpace E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H) [I.Boundaryless]
  {G : Type*} [TopologicalSpace G] [T2Space G] [ChartedSpace H G] [Group G] [LieGroup I ∞ G]

local notation "𝔤" => GroupLieAlgebra I G

private local instance : LieGroup I (minSmoothness ℝ 3) G := LieGroup.of_le (n := ∞) (by simp)

local notation "adModel(" x ")" => (LieAlgebra.ad ℝ 𝔤 x : E →ₗ[ℝ] E)

/-- Act on the affine normal slice by the product of one-parameter
subgroups in the negative orbit parameter directions. -/
def adjointNormalSlice (x : E) (P W : Submodule ℝ E) (p : P × W) : E :=
  groupTangentConjugation I (subspaceParameterProduct I P (-p.1) : G) (x + (p.2 : E))

@[simp]
theorem adjointNormalSlice_zero (x : E) (P W : Submodule ℝ E) :
    adjointNormalSlice (G := G) I x P W 0 = x := by
  simp [adjointNormalSlice, groupTangentConjugation_one]
  rfl

theorem contDiff_adjointNormalSlice (x : E) (P W : Submodule ℝ E) :
    ContDiff ℝ ∞ (adjointNormalSlice (G := G) I x P W) := by
  have hP : ContMDiff 𝓘(ℝ, P × W) I ∞
      (fun p : P × W => (subspaceParameterProduct I P (-p.1) : G)) :=
    (contMDiff_subspaceParameterProduct I P).comp (contDiff_fst.neg.contMDiff)
  have hA := ((contMDiff_groupTangentConjugation I).comp hP).contDiff
  have hB : ContDiff ℝ ∞ (fun p : P × W => x + (p.2 : E)) :=
    contDiff_const.add (W.subtypeL.contDiff.comp contDiff_snd)
  exact hA.clm_apply hB

private theorem hasFDerivAt_adjointParameterProduct (P : Submodule ℝ E) :
    HasFDerivAt
      (fun p : P => (show E →L[ℝ] E from
        groupTangentConjugation I (subspaceParameterProduct I P p : G)))
      ((continuousLieAdjoint (G := G) I).comp P.subtypeL) 0 := by
  let a : P → G := subspaceParameterProduct I P
  let c := extChartAt I (1 : G)
  have ha0 : a 0 = 1 := subspaceParameterProduct_zero I P
  have ha : HasMFDerivAt 𝓘(ℝ, P) I a 0 P.subtypeL :=
    hasMFDerivAt_subspaceParameterProduct I P
  have hc := (mdifferentiableAt_extChartAt (I := I) (mem_chart_source H (1 : G))).hasMFDerivAt
  rw [mfderiv_extChartAt_self] at hc
  have hc' : HasMFDerivAt I 𝓘(ℝ, E) c (a 0) (ContinuousLinearMap.id ℝ E) := by
    rw [ha0]
    exact hc
  have hchart : HasFDerivAt ((c : G → E) ∘ a) P.subtypeL 0 := by
    have h := (hc'.comp 0 ha).hasFDerivAt
    change HasFDerivAt ((c : G → E) ∘ a)
      ((ContinuousLinearMap.id ℝ E).comp P.subtypeL) 0 at h
    exact h.congr_fderiv (ContinuousLinearMap.id_comp _)
  have hAdj : HasFDerivAt (fun z : E => (show E →L[ℝ] E from
      groupTangentConjugation I (c.symm z)))
      (continuousLieAdjoint (G := G) I) ((c ∘ a) 0) := by
    simpa only [Function.comp_apply, ha0] using
      (hasFDerivAt_groupTangentConjugation_in_chart (G := G) I)
  refine (hAdj.comp 0 hchart).congr_of_eventuallyEq ?_
  have hsrc : c.source ∈ 𝓝 (a 0) := by
    rw [ha0]
    exact extChartAt_source_mem_nhds (I := I) (1 : G)
  filter_upwards [ha.continuousAt.preimage_mem_nhds hsrc] with p hp
  change groupTangentConjugation I (a p) = (groupTangentConjugation I (c.symm (c (a p))) :
    E →L[ℝ] E)
  rw [c.left_inv hp]

/-- The orbit-plus-normal isomorphism as a continuous linear equivalence on
the normed model spaces. -/
def adjointNormalSliceLinearEquiv {x : E} {P W : Submodule ℝ E}
    (hP : IsCompl adModel(x).ker P) (hW : IsCompl adModel(x).range W) :
    (P × W) ≃L[ℝ] E :=
  (show (P × W) ≃ₗ[ℝ] E from
    adjointNormalTransverseEquiv (L := 𝔤) hP hW).toContinuousLinearEquiv

theorem hasFDerivAt_adjointNormalSlice (x : E) {P W : Submodule ℝ E}
    (hP : IsCompl adModel(x).ker P)
    (hW : IsCompl adModel(x).range W) :
    HasFDerivAt (adjointNormalSlice (G := G) I x P W)
      (adjointNormalSliceLinearEquiv I hP hW : P × W →L[ℝ] E) 0 := by
  let q : P × W →L[ℝ] P := -(ContinuousLinearMap.fst ℝ P W)
  let B : P × W →L[ℝ] E := W.subtypeL.comp (ContinuousLinearMap.snd ℝ P W)
  let A (p : P) : E →L[ℝ] E := groupTangentConjugation I (subspaceParameterProduct I P p : G)
  have hA : HasFDerivAt A ((continuousLieAdjoint (G := G) I).comp P.subtypeL) (q 0) := by
    rw [map_zero]
    exact hasFDerivAt_adjointParameterProduct (G := G) I P
  have hd := (hA.comp 0 q.hasFDerivAt).clm_apply (B.hasFDerivAt.const_add x)
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  change A (q 0) (B p) + continuousLieAdjoint (G := G) I (q p : E) (x + B 0) =
    (adjointNormalTransverseEquiv (L := 𝔤) hP hW p : E)
  rw [map_zero q, map_zero B, add_zero,
    show A 0 = ContinuousLinearMap.id ℝ E from by simp [A, groupTangentConjugation_one],
    ContinuousLinearMap.id_apply, continuousLieAdjoint_apply,
    adjointNormalTransverseEquiv_apply, adjointNormalTransverseMap_apply]
  let u : 𝔤 := (p.1 : E)
  let w : 𝔤 := (p.2 : E)
  let z : 𝔤 := x
  change w + ⁅-u, z⁆ = ⁅z, u⁆ + w
  rw [neg_lie, lie_skew, add_comm]

/-- Complementary source and target spaces give a partial diffeomorphism
from the adjoint slice parameters onto a neighborhood of the base point. -/
theorem exists_adjointNormalSlice_chart (x : E) {P W : Submodule ℝ E}
    (hP : IsCompl adModel(x).ker P)
    (hW : IsCompl adModel(x).range W) :
    ∃ e : PartialDiffeomorph 𝓘(ℝ, P × W) 𝓘(ℝ, E) (P × W) E ∞,
      0 ∈ e.source ∧ EqOn (adjointNormalSlice (G := G) I x P W) e e.source := by
  let : CompleteSpace (P × W) := FiniteDimensional.complete ℝ (P × W)
  let f := adjointNormalSlice (G := G) I x P W
  have hf : ContDiff ℝ ∞ f := contDiff_adjointNormalSlice (G := G) I x P W
  let B := adjointNormalSliceLinearEquiv I hP hW
  have hd : HasFDerivAt f (B : P × W →L[ℝ] E) 0 := hasFDerivAt_adjointNormalSlice I x hP hW
  let e := hf.contDiffAt.toOpenPartialHomeomorph f hd (by simp)
  let V := (fderiv ℝ f) ⁻¹' {L | ContinuousLinearMap.IsInvertible L}
  have hV : IsOpen V := ContinuousLinearMap.isOpen_setOfPred_isInvertible.preimage
    (hf.continuous_fderiv (by simp))
  let e' := e.restrOpen V hV
  have h0 : (0 : P × W) ∈ e'.source := by
    refine ⟨hf.contDiffAt.mem_toOpenPartialHomeomorph_source hd (by simp), ?_⟩
    change (fderiv ℝ f 0).IsInvertible
    rw [hd.fderiv]
    exact ⟨B, rfl⟩
  have hfwd : ⇑e' = f := rfl
  refine ⟨{
    toPartialEquiv := e'.toPartialEquiv
    open_source := e'.open_source
    open_target := e'.open_target
    contMDiffOn_toFun := hf.contDiffOn.contMDiffOn
    contMDiffOn_invFun := ?_ }, h0, fun _ _ => rfl⟩
  intro y hy
  obtain ⟨C, hC⟩ := (e'.map_target hy).2
  have hder : HasFDerivAt e' (C : P × W →L[ℝ] E) (e'.symm y) := by
    rw [hfwd]
    exact ((hf.differentiable (by simp) _).hasFDerivAt).congr_fderiv hC.symm
  have hs : ContDiffAt ℝ ∞ e' (e'.symm y) := hfwd ▸ hf.contDiffAt
  exact (e'.contDiffAt_symm hy hder hs).contMDiffAt.contMDiffWithinAt

private theorem mem_adjointNilpotentRankSet_lieEquiv_iff
    {L : Type*} [LieRing L] [LieAlgebra ℝ L]
    (φ : L ≃ₗ⁅ℝ⁆ L) (x : L) (r : ℕ) :
    φ x ∈ adjointNilpotentRankSet r ↔ x ∈ adjointNilpotentRankSet r := by
  let e := φ.toLinearEquiv
  let A := LieAlgebra.ad ℝ L x
  let B := LieAlgebra.ad ℝ L (φ x)
  have hB : B = e.conjAlgEquiv ℝ A := by
    apply LinearMap.ext
    intro y
    change ⁅φ x, y⁆ = φ ⁅x, φ.symm y⁆
    rw [φ.map_lie, LieEquiv.apply_symm_apply]
  have hrange : B.range = A.range.map e.toLinearMap := by
    rw [hB, LinearEquiv.conjAlgEquiv_apply, ← LinearMap.comp_assoc,
      LinearMap.range_comp_of_range_eq_top _ (LinearMap.range_eq_top.mpr e.symm.surjective),
      LinearMap.range_comp]
  have hr : finrank ℝ B.range = finrank ℝ A.range :=
    hrange ▸ (Submodule.equivMapOfInjective e.toLinearMap e.injective A.range).symm.finrank_eq
  have hn : IsNilpotent B ↔ IsNilpotent A := hB ▸
    IsNilpotent.map_iff (e.conjAlgEquiv ℝ).injective
  change IsNilpotent B ∧ finrank ℝ B.range ≤ r ↔
    IsNilpotent A ∧ finrank ℝ A.range ≤ r
  rw [hr, hn]

/-- In the adjoint chart near an adjoint-nilpotent point, the nilpotent set
of rank at most that of the base point pulls back to the zero section. -/
theorem eventually_adjointNormalSlice_mem_adjointNilpotentRankSet_iff
    [LieAlgebra.IsKilling ℝ 𝔤] {x : 𝔤}
    (d : NilpotentNormalEulerData x) (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    (P : Submodule ℝ E) :
    let W : Submodule ℝ E := d.normal
    ∀ᶠ p : P × W in 𝓝 0,
      adjointNormalSlice (G := G) I x P W p ∈
        adjointNilpotentRankSet (L := 𝔤) (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range) ↔
        p.2 = 0 := by
  let W : Submodule ℝ E := d.normal
  have hV := eventually_eq_zero_of_nilpotent_of_adjointRank_le d
  have hs : Tendsto (Prod.snd : P × W → W) (𝓝 0) (𝓝 0) := continuous_snd.continuousAt
  refine (hs.eventually hV).mono ?_
  intro p hp
  let r := finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range
  let g : G := subspaceParameterProduct I P (-p.1)
  change groupTangentConjugationLieEquiv I g (x + d.normal.subtype p.2) ∈
    adjointNilpotentRankSet r ↔ p.2 = 0
  rw [mem_adjointNilpotentRankSet_lieEquiv_iff]
  constructor
  · intro hm
    exact hp hm.1 hm.2
  · intro h
    rw [h, map_zero, add_zero]
    exact ⟨hx, le_rfl⟩

/-- A product of open neighborhoods within the local chart suffices for
the zero-section description of the bounded nilpotent rank set. -/
theorem exists_nilpotentAdjointSlice_chart
    [LieAlgebra.IsKilling ℝ 𝔤] {x : 𝔤}
    (d : NilpotentNormalEulerData x) (hx : IsNilpotent (LieAlgebra.ad ℝ 𝔤 x))
    {P : Submodule ℝ E} (hP : IsCompl adModel(x).ker P) :
    let W : Submodule ℝ E := d.normal
    ∃ (e : PartialDiffeomorph 𝓘(ℝ, P × W) 𝓘(ℝ, E) (P × W) E ∞)
      (U : Opens P) (V : Opens W),
      0 ∈ U ∧ 0 ∈ V ∧ ((U : Set P) ×ˢ (V : Set W)) ⊆ e.source ∧
      EqOn (adjointNormalSlice (G := G) I x P W) e e.source ∧
      ∀ p ∈ (U : Set P) ×ˢ (V : Set W),
        e p ∈ adjointNilpotentRankSet (L := 𝔤) (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range) ↔
          p.2 = 0 := by
  let W : Submodule ℝ E := d.normal
  obtain ⟨e, h0, he⟩ := exists_adjointNormalSlice_chart (G := G) I x hP
    (W := W) d.isCompl_normal
  let S := {p : P × W | adjointNormalSlice (G := G) I x P W p ∈
    adjointNilpotentRankSet (L := 𝔤) (finrank ℝ (LieAlgebra.ad ℝ 𝔤 x).range) ↔ p.2 = 0}
  have hS : S ∈ 𝓝 (0 : P × W) :=
    eventually_adjointNormalSlice_mem_adjointNilpotentRankSet_iff I d hx P
  have hU : e.source ∩ S ∈ 𝓝 (0 : P × W) :=
    inter_mem (e.open_source.mem_nhds h0) hS
  have hprod := (nhds_basis_opens (0 : P)).prod_nhds (nhds_basis_opens (0 : W))
  obtain ⟨⟨U, V⟩, ⟨hU, hV⟩, hUV⟩ := hprod.mem_iff.mp hU
  refine ⟨e, ⟨U, hU.2⟩, ⟨V, hV.2⟩, hU.1, hV.1, fun p hp => (hUV hp).1, he, ?_⟩
  intro p hp
  rw [← he (hUV hp).1]
  exact (hUV hp).2

end Langlands.Geometry.Manifold

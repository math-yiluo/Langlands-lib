import Langlands.Algebra.AdjointCentralizerTransverseAction
import Langlands.Geometry.Manifold.NilpotentAdjointCoordinates

/-!
# Adjoint slice coordinates along a semisimple centralizer

Invertibility of the transverse adjoint action supplies a local chart with
one parameter along the orbit and the other in the centralizer.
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

/-- The centralizer as a submodule of the normed model. -/
abbrev adjointCentralizerModel (s : 𝔤) : Submodule ℝ E :=
  (adjointCentralizer (K := ℝ) s).toSubmodule

/-- The transverse adjoint range as a submodule of the normed model. -/
abbrev adjointCentralizerRangeModel (s : 𝔤) : Submodule ℝ E := adModel(s).range

local notation "Centralizer(" s ")" => adjointCentralizerModel (G := G) I s
local notation "Transverse(" s ")" => adjointCentralizerRangeModel (G := G) I s

private theorem hasFDerivAt_transverseParameterProduct (P : Submodule ℝ E) :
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

private def adjointSliceTangentMap (x : E) (P W : Submodule ℝ E) :
    P × W →L[ℝ] E :=
  LinearMap.toContinuousLinearMap ((adModel(x).comp P.subtype).coprod W.subtype)

private theorem hasFDerivAt_adjointSliceTangentMap (x : E) (P W : Submodule ℝ E) :
    HasFDerivAt (adjointNormalSlice (G := G) I x P W)
      (adjointSliceTangentMap (G := G) I x P W) 0 := by
  let q : P × W →L[ℝ] P := -(ContinuousLinearMap.fst ℝ P W)
  let B : P × W →L[ℝ] E := W.subtypeL.comp (ContinuousLinearMap.snd ℝ P W)
  let A (p : P) : E →L[ℝ] E := groupTangentConjugation I (subspaceParameterProduct I P p : G)
  have hA : HasFDerivAt A ((continuousLieAdjoint (G := G) I).comp P.subtypeL) (q 0) := by
    rw [map_zero]
    exact hasFDerivAt_transverseParameterProduct (G := G) I P
  have hd := (hA.comp 0 q.hasFDerivAt).clm_apply (B.hasFDerivAt.const_add x)
  refine hd.congr_fderiv ?_
  apply ContinuousLinearMap.ext
  intro p
  let F : End ℝ E := adModel(x)
  change A (q 0) (B p) + continuousLieAdjoint (G := G) I (q p : E) (x + B 0) =
    F (p.1 : E) + (p.2 : E)
  rw [map_zero q, map_zero B, add_zero,
    show A 0 = ContinuousLinearMap.id ℝ E from by simp [A, groupTangentConjugation_one],
    ContinuousLinearMap.id_apply, continuousLieAdjoint_apply]
  let u : 𝔤 := (p.1 : E)
  let w : 𝔤 := (p.2 : E)
  let z : 𝔤 := x
  change w + ⁅-u, z⁆ = ⁅z, u⁆ + w
  rw [neg_lie, lie_skew, add_comm]

/-- The derivative isomorphism in centralizer coordinates, obtained from the
invertible endomorphism of the transverse summand. -/
def adjointCentralizerSliceLinearEquiv (s : 𝔤) (x : adjointCentralizer (K := ℝ) s)
    (hs : adModel(s).IsSemisimple)
    (hx : IsUnit (adjointCentralizerTransverseAction s x)) :
    (Transverse(s) × Centralizer(s)) ≃L[ℝ] E :=
  let T : End ℝ Transverse(s) := adjointCentralizerTransverseAction (K := ℝ) s x
  let eT := LinearEquiv.ofBijective T ((Module.End.isUnit_iff T).mp hx)
  ((eT.prodCongr (LinearEquiv.refl ℝ Centralizer(s))).trans
    (Submodule.prodEquivOfIsCompl _ _ (isCompl_adjointCentralizer_range hs).symm)).toContinuousLinearEquiv

omit [I.Boundaryless] [T2Space G] in
theorem adjointCentralizerSliceLinearEquiv_apply (s : 𝔤) (x : adjointCentralizer (K := ℝ) s)
    (hs : adModel(s).IsSemisimple)
    (hx : IsUnit (adjointCentralizerTransverseAction s x)) (p : Transverse(s) × Centralizer(s)) :
    let F : End ℝ E := adModel((x : 𝔤))
    adjointCentralizerSliceLinearEquiv (G := G) I s x hs hx p =
      F (p.1 : E) + (p.2 : E) := rfl

/-- The affine centralizer slice at the base point, conjugated by the transverse
parameters, is a smooth coordinate map near the origin. -/
theorem exists_adjointCentralizerSlice_chart (s : 𝔤) (x : adjointCentralizer (K := ℝ) s)
    (hs : adModel(s).IsSemisimple)
    (hx : IsUnit (adjointCentralizerTransverseAction s x)) :
    let P := Transverse(s)
    let W := Centralizer(s)
    ∃ e : PartialDiffeomorph 𝓘(ℝ, P × W) 𝓘(ℝ, E) (P × W) E ∞,
      0 ∈ e.source ∧ EqOn (adjointNormalSlice (G := G) I (x : 𝔤) P W) e e.source := by
  let P := Transverse(s)
  let W := Centralizer(s)
  let : CompleteSpace (P × W) := FiniteDimensional.complete ℝ (P × W)
  let f := adjointNormalSlice (G := G) I (x : 𝔤) P W
  have hf : ContDiff ℝ ∞ f := contDiff_adjointNormalSlice (G := G) I (x : 𝔤) P W
  let B := adjointCentralizerSliceLinearEquiv (G := G) I s x hs hx
  have hd : HasFDerivAt f (B : P × W →L[ℝ] E) 0 := by
    apply (hasFDerivAt_adjointSliceTangentMap (G := G) I (x : 𝔤) P W).congr_fderiv
    apply ContinuousLinearMap.ext
    intro p
    exact (adjointCentralizerSliceLinearEquiv_apply (G := G) I s x hs hx p).symm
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

variable [LieAlgebra.IsKilling ℝ
  (GroupLieAlgebra I G ⧸ LieAlgebra.center ℝ (GroupLieAlgebra I G))]

/-- The semisimple part of the adjoint endomorphism gives a centralizer
chart around every point. -/
theorem exists_adjointJordanCentralizerSlice_chart (x : 𝔤) :
    let s : 𝔤 := adjointJordanSemisimpleElement (K := ℝ) x
    let P := Transverse(s)
    let W := Centralizer(s)
    ∃ e : PartialDiffeomorph 𝓘(ℝ, P × W) 𝓘(ℝ, E) (P × W) E ∞,
      0 ∈ e.source ∧ EqOn (adjointNormalSlice (G := G) I x P W) e e.source :=
  exists_adjointCentralizerSlice_chart (G := G) I _ (adjointJordanCentralizerPoint x)
    (isSemisimple_ad_adjointJordanSemisimpleElement x)
    (isUnit_adjointCentralizerTransverseAction_jordan x)

end Langlands.Geometry.Manifold

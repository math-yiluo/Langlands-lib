import Langlands.Representation.NormalizedIntertwining.SegmentReversalChamber
import Langlands.Representation.NormalizedIntertwining.SegmentReversalFlatStages
import Langlands.Representation.NormalizedIntertwining.CocyclePrinciple
import Langlands.Representation.NormalizedIntertwining.AdjacentIntegralComparison
import Langlands.Representation.NormalizedIntertwining.RestrictedCocycle

/-! Continuation of the comparison between simultaneous reversal and local reversals. -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Geometric HarmonicAnalysis Set
open scoped TensorProduct

universe uF uV

private theorem isEntireFamily_multilinear {ι κ : Type} [Fintype ι] [Fintype κ]
    {V : κ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    {W : Type*} [AddCommGroup W] [Module ℂ W]
    (A : MultilinearMap ℂ V W) {E : ∀ i, (ι → ℂ) → V i}
    (hE : ∀ i, IsEntireFamily (E i)) : IsEntireFamily (fun t => A (fun i => E i t)) := by
  classical
  choose n c v hc h using hE
  have heq : (fun t => A (fun i => E i t)) =
      fun t => ∑ j : ∀ i, Fin (n i), (∏ i, c i (j i) t) • A (fun i => v i (j i)) := by
    funext t
    simp only [h, A.map_sum (fun i j => c i j t • v i j), A.map_smul_univ]
  rw [heq]
  exact IsEntireFamily.sum _ fun j _ =>
    (IsEntireFamily.const (A (fun i => v i (j i)))).smul
      (IsEntire.finsetProd _ fun i _ => hc i (j i))

private theorem isEntireFamily_tensorMap {ι κ : Type} [Fintype ι] [Fintype κ]
    {V W : κ → Type*} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (A : ∀ i, (ι → ℂ) → V i →ₗ[ℂ] W i)
    (hA : ∀ i v, IsEntireFamily (fun t => A i t v)) (z : ⨂[ℂ] i, V i) :
    IsEntireFamily (fun t => PiTensorProduct.map (fun i => A i t) z) := by
  induction z using PiTensorProduct.induction_on with
  | smul_tprod c v =>
    simp only [map_smul, PiTensorProduct.map_tprod]
    exact (isEntireFamily_multilinear (PiTensorProduct.tprod ℂ) (fun i => hA i (v i))).smul
      (IsEntire.const c)
  | add v w hv hw =>
    simpa only [map_add] using hv.add hw

section Evaluation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := T.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T k π
local notation "D₀" => segmentLocalBlocks T n k π
local notation "S₁" i => permutedShape (S₀ i) Fin.revPerm
local notation "D₁" i => permutedBlocks (T := T) (B := S₀ i) Fin.revPerm (D₀ i)
local notation "N₀" => (∑ i, (k i + 1) * (n i + 1))

private def reversalTensorFlatten :
    (⨂[ℂ] i : Fin m, BlockTensor T (S₁ i) (D₁ i)) →ₗ[ℂ]
      BlockTensor T (permutedShape B₀ w) (permutedBlocks (T := T) (B := B₀) w ρ₀) :=
  (segmentReversalTensorEquiv T n k π).symm.toLinearMap.comp
    ((segmentTensorRegroup T n k π).symm.toLinearMap.comp
      (PiTensorProduct.map (fun i => (segmentLocalReversalTensorEquiv T n k π i).toLinearMap)))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private def reversalLocalEval (a : ∀ i, Fin (k i + 1) → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a) (i : Fin m) :
    (segmentInnerBlocks T n k π a i : Type (max uF uV)) →ₗ[ℂ]
      BlockTensor T (S₁ i) (D₁ i) :=
  (LinearMap.proj (R := ℂ) (φ := fun _ : maximalCompact T ((C₀).size i) =>
    BlockTensor T (S₁ i) (D₁ i)) 1).comp (compactRestriction.comp (A i).toLinearMap)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 3000000 in
private theorem segmentReversalMapInStages_eval
    (a : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π a)
    (f : induced T B₀ ρ₀ (segmentParametersWithOffsets k a t))
    (g : GeneralLinear N₀ F.Carrier) :
    letI := T.topology
    let M := @segmentReversalMapInStages.{uF, uV} p _ F T m n k π a t A
    let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
    inducedEval (B := permutedShape B₀ w) (π := permutedBlocks (T := T) (B := B₀) w ρ₀)
        (s := permutedParameter (B := B₀) w (segmentParametersWithOffsets k a t)) (M f) g =
      reversalTensorFlatten.{uF, uV} T n k π
        (PiTensorProduct.map (reversalLocalEval.{uF, uV} T n k π a A)
          (inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) (E f) g)) := by
  let := T.topology
  let H := @segmentReverseInductionStages.{uF, uV} p _ F T m n k π a t
  let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let A' := @segmentLocalReversalInStages.{uF, uV} p _ F T m n k π a A
  let M := @segmentReversalInducedMap.{uF, uV} p _ F T m n k π a t A
  let R := (segmentReversalTensorEquiv T n k π).symm.toLinearMap
  let L := @reversalTensorFlatten.{uF, uV} p _ F T m n k π
  let e := @reversalLocalEval.{uF, uV} p _ F T m n k π a A
  let a' : ∀ i, Fin (k i + 1) → ℂ := fun i j => a i j.rev
  let ev := @segmentTensorEvaluation.{uF, uV} p _ F T m n k π a'
  let z := inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) (E f) g
  have h₁ := @segmentReverseInductionStages_symm_eval.{uF, uV} p _ F T m n k π a t (M (E f)) g
  have h₂ := inducedEval_inducedBlockMap (B := C₀)
    (π := segmentInnerBlocks T n k π a) (π' := segmentInnerBlocks T n k π a') A' t (E f) g
  let Aₗ (i : Fin m) := (A' i).toLinearMap
  have hm : R.comp (ev.comp (PiTensorProduct.map Aₗ)) = L.comp (PiTensorProduct.map e) := by
    apply PiTensorProduct.ext
    apply MultilinearMap.ext
    intro v
    change R (ev (PiTensorProduct.map Aₗ (PiTensorProduct.tprod ℂ v))) =
      L (PiTensorProduct.map e (PiTensorProduct.tprod ℂ v))
    let c (i : Fin m) := @segmentLocalReverseShapeEquiv.{uF, uV} p _ F T m n k π i (a i)
    let r (i : Fin m) := @segmentLocalReversalTensorEquiv.{uF, uV} p _ F T m n k π i
    have hv (i : Fin m) :
        inducedEval (B := S₀ i) (π := D₀ i) (s := a' i) (Aₗ i (v i)) 1 = r i (e i (v i)) := by
      have h := @segmentLocalReverseShapeEquiv_symm_eval.{uF, uV} p _ F T m n k π
        i (a i) (c i (A i (v i))) 1
      change inducedEval (B := S₁ i) (π := D₁ i) (s := permutedParameter (B := S₀ i) Fin.revPerm (a i))
          ((c i).symm (c i (A i (v i)))) 1 =
        (r i).symm (inducedEval (B := S₀ i) (π := D₀ i) (s := a' i) (Aₗ i (v i)) 1) at h
      rw [(c i).symm_apply_apply] at h
      have h' := congrArg (r i : _ → _) h
      rw [(r i).apply_symm_apply] at h'
      exact h'.symm
    let regroup := (segmentTensorRegroup T n k π).symm
    have he := @segmentTensorEvaluation_tprod.{uF, uV} p _ F T m n k π a' (fun i => Aₗ i (v i))
    have hL : L (PiTensorProduct.tprod ℂ (fun i => e i (v i))) =
        R (regroup (PiTensorProduct.tprod ℂ (fun i => r i (e i (v i))))) :=
      congrArg (fun x => R (regroup x))
        (PiTensorProduct.map_tprod (fun i => (r i).toLinearMap) (fun i => e i (v i)))
    exact (congrArg (fun x => R (ev x)) (PiTensorProduct.map_tprod Aₗ v)).trans
      ((congrArg R he).trans
        ((congrArg (fun x => R (regroup (PiTensorProduct.tprod ℂ x))) (funext hv)).trans
          (hL.symm.trans (congrArg L (PiTensorProduct.map_tprod e v)).symm)))
  exact h₁.trans ((congrArg (fun x => R (ev x)) h₂).trans (LinearMap.congr_fun hm z))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 800000 in
private theorem segmentReversalMapInStages_eval_extendParameter
    (a b : ∀ i, Fin (k i + 1) → ℂ) (t : Fin m → ℂ)
    (A : SegmentLocalReversal.{uF, uV} T n k π b)
    (f : induced T B₀ ρ₀ (segmentParametersWithOffsets k a t))
    (g : maximalCompact T N₀) :
    let M := @segmentReversalMapInStages.{uF, uV} p _ F T m n k π b t A
    let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
    let e := @reversalLocalEval.{uF, uV} p _ F T m n k π b A
    let s := segmentParametersWithOffsets k b t
    let f' := extendParameter (B := B₀) (π := ρ₀) (s := segmentParametersWithOffsets k a t) f s
    let ρ' := permutedBlocks (T := T) (B := B₀) w ρ₀
    compactRestriction (B := permutedShape B₀ w) (π := ρ') (s := permutedParameter (B := B₀) w s)
        (M f') g =
      reversalTensorFlatten.{uF, uV} T n k π
        (PiTensorProduct.map (fun i => (e i).comp (segmentLocalFlat.{uF, uV} T n k π i (a i) (b i)))
          (inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) (E f) g)) := by
  let L := @reversalTensorFlatten.{uF, uV} p _ F T m n k π
  let e := @reversalLocalEval.{uF, uV} p _ F T m n k π b A
  let c (i : Fin m) := segmentLocalFlat.{uF, uV} T n k π i (a i) (b i)
  let f' := extendParameter (B := B₀) (π := ρ₀) (s := segmentParametersWithOffsets k a t) f
    (segmentParametersWithOffsets k b t)
  let E := @segmentInductionStages.{uF, uV} p _ F T m n k π a t
  let z := inducedEval (B := C₀) (π := segmentInnerBlocks T n k π a) (s := t) (E f) g
  have h := @segmentReversalMapInStages_eval.{uF, uV} p _ F T m n k π b t A f' g
  have hz := @segmentStageTensor_extendParameter.{uF, uV} p _ F T m n k π a b t f g
  have hc := LinearMap.congr_fun (PiTensorProduct.map_comp (f := c) (g := e)) z
  exact h.trans ((congrArg (fun x => L (PiTensorProduct.map e x)) hz).trans (congrArg L hc.symm))

end Evaluation

section Continuation

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p}
  (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
  (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
  {m : ℕ} (n k : Fin m → ℕ)
  (π : letI := F.canonicalTopologicalData.topology
    ∀ i, SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear (n i + 1) F.Carrier))

local notation "T₀" => F.canonicalTopologicalData
local notation "B₀" => segmentShape n k
local notation "C₀" => segmentBlockShape n k
local notation "S₀" => segmentRefinement n k
local notation "w" => segmentReversal k
local notation "ρ₀" => segmentBlocks T₀ k π
local notation "D₀" => segmentLocalBlocks T₀ n k π
local notation "B₁" => permutedShape B₀ w
local notation "ρ₁" => permutedBlocks (T := T₀) (B := B₀) w ρ₀
local notation "S₁" i => permutedShape (S₀ i) Fin.revPerm
local notation "D₁" i => permutedBlocks (T := T₀) (B := S₀ i) Fin.revPerm (D₀ i)
local notation "I₀" => Fin (∑ i, (k i + 1))
local notation "N₀" => (∑ i, (k i + 1) * (n i + 1))

variable (t : Fin m → ℂ) (hπ : letI := F.canonicalTopologicalData.topology; ∀ i, (π i).IsAdmissible)
  (P : SegmentReversalPresentation.{uF, uV} k n π)
  (Q : SegmentLocalReversalPresentations.{uF, uV} k n π)
  (hP : IsNormalizedPresentation.{uF, uV} F ψ ν (B := segmentShape n k) (segmentReversal k)
    (segmentBlocks.{uF, max uF uV} F.canonicalTopologicalData (n := n) k π) P)
  (hQ : ∀ i : Fin m, IsNormalizedPresentation.{uF, uV} F ψ ν (B := segmentRefinement n k i)
    Fin.revPerm (segmentLocalBlocks.{uF, uV} F.canonicalTopologicalData n k π i) (Q i))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 900000 in
private theorem reversalLocalEval_num_chart (i : Fin m)
    (a b : ∀ i, Fin (k i + 1) → ℂ) (x : induced T₀ (S₀ i) (D₀ i) (a i)) :
    let A : SegmentLocalReversal.{uF, uV} T₀ n k π b := fun j => (Q j).num (b j)
    reversalLocalEval.{uF, uV} T₀ n k π b A i (segmentLocalFlat.{uF, uV} T₀ n k π i (a i) (b i) x) =
      (LinearMap.proj (R := ℂ) (φ := fun _ : maximalCompact T₀ ((C₀).size i) =>
        BlockTensor T₀ (S₁ i) (D₁ i)) 1)
        ((Q i).chartNumerator (parameterPoint T₀ (b i))
          (compactRestriction (B := S₀ i) (π := D₀ i) (s := a i) x)) := by
  let x' : induced T₀ (S₀ i) (D₀ i) (b i) :=
    extendParameter (B := S₀ i) (π := D₀ i) (s := a i) x (b i)
  let c := compactRestriction (B := S₀ i) (π := D₀ i) (s := a i) x
  let Qᵢ : RationalFamily (T := T₀) (B := S₀ i) (B' := S₁ i)
      (D₀ i) (D₁ i) id (permutedParameter (B := S₀ i) Fin.revPerm) := Q i
  let e := LinearMap.proj (R := ℂ) (φ := fun _ : maximalCompact T₀ ((C₀).size i) =>
    BlockTensor T₀ (S₁ i) (D₁ i)) 1
  have hr : compactRestriction (B := S₀ i) (π := D₀ i) (s := b i) x' = c :=
    compactRestriction_extendParameter (B := S₀ i) (π := D₀ i) (s := a i) x (b i)
  have h := Qᵢ.chart (b i) x'
  exact congrArg (e : _ → _) (h.trans (congrArg (Qᵢ.chartNumerator (parameterPoint T₀ (b i))) hr))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 900000 in
private theorem isEntireFamily_localReversalEval (a : ∀ i, Fin (k i + 1) → ℂ)
    (i : Fin m) (x : induced T₀ (S₀ i) (D₀ i) (a i)) :
    IsEntireFamily (fun (v : I₀ → ℂ) =>
      let b := fun j => segmentOffsetProjection k j v
      let A : SegmentLocalReversal.{uF, uV} T₀ n k π b := fun j => (Q j).num (b j)
      reversalLocalEval.{uF, uV} T₀ n k π b A i (segmentLocalFlat.{uF, uV} T₀ n k π i (a i) (b i) x)) := by
  let c := compactRestriction (B := S₀ i) (π := D₀ i) (s := a i) x
  let ev := LinearMap.proj (R := ℂ) (φ := fun _ : maximalCompact T₀ ((C₀).size i) =>
    BlockTensor T₀ (S₁ i) (D₁ i)) 1
  let Qᵢ : RationalFamily (T := T₀) (B := S₀ i) (B' := S₁ i)
      (D₀ i) (D₁ i) id (permutedParameter (B := S₀ i) Fin.revPerm) := Q i
  let e := segmentOffsetProjection k i
  let V (v : I₀ → ℂ) := ev (Qᵢ.chartNumerator (parameterPoint T₀ (e v)) c)
  have hV : IsEntireFamily V := ((Qᵢ.isEntireFamily_chartNumerator c).comp_clm e).map ev
  exact (funext fun v => @reversalLocalEval_num_chart.{uF, uV} p _ F m n k π Q i a
    (fun j => segmentOffsetProjection k j v) x).symm ▸ hV

private abbrev reversalOffsets (v : I₀ → ℂ) := fun i => segmentOffsetProjection k i v

local notation "offsets" => reversalOffsets k
local notation "parameters" => fun v => segmentParametersWithOffsets k (offsets v) t

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private def reversalNumeratorAt (v : I₀ → ℂ) :
    InducedMap T₀ B₀ ρ₀ (parameters v)
      (B' := B₁) ρ₁ (permutedParameter (B := B₀) w (parameters v)) :=
  @segmentReversalMapInStages.{uF, uV} p _ F T₀ m n k π (offsets v) t
    (fun i => (Q i).num (offsets v i))

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private def reversalCompactEvaluation (v : I₀ → ℂ) (f : induced T₀ B₀ ρ₀ (parameters v))
    (g : maximalCompact T₀ N₀) :
    InducedMap T₀ B₀ ρ₀ (parameters v) (B' := B₁) ρ₁
        (permutedParameter (B := B₀) w (parameters v)) →ₗ[ℂ] BlockTensor T₀ B₁ ρ₁ where
  toFun B := compactRestriction (B := B₁) (π := ρ₁)
    (s := permutedParameter (B := B₀) w (parameters v)) (B f) g
  map_add' B C := by
    simp only [Representation.IntertwiningMap.coe_add, map_add, Pi.add_apply]
  map_smul' c B := by
    simp only [Representation.IntertwiningMap.smul_apply, map_smul, Pi.smul_apply, RingHom.id_apply]

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 600000 in
private def reversalNumeratorEvaluation (u : I₀ → ℂ) (f : induced T₀ B₀ ρ₀ (parameters u))
    (g : maximalCompact T₀ N₀) (v : I₀ → ℂ) : BlockTensor T₀ B₁ ρ₁ :=
  @reversalCompactEvaluation.{uF, uV} p _ F m n k π t v
    (extendParameter (B := B₀) (π := ρ₀) (s := parameters u) f (parameters v)) g
    (@reversalNumeratorAt.{uF, uV} p _ F m n k π t Q v)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1200000 in
private theorem isEntireFamily_segmentReversalEval (u : I₀ → ℂ)
    (f : induced T₀ B₀ ρ₀ (parameters u))
    (g : maximalCompact T₀ N₀) :
    IsEntireFamily (@reversalNumeratorEvaluation.{uF, uV} p _ F m n k π t Q u f g) := by
  let := F.canonicalTopologicalData.topology
  let A (v : I₀ → ℂ) : SegmentLocalReversal.{uF, uV} T₀ n k π (offsets v) :=
    fun i => (Q i).num (offsets v i)
  let Y := @reversalNumeratorEvaluation.{uF, uV} p _ F m n k π t Q u f g
  let E := @segmentInductionStages.{uF, uV} p _ F T₀ m n k π (offsets u) t
  let D := @segmentInnerBlocks.{uF, uV} p _ F T₀ m n k π (offsets u)
  let Z := inducedEval (B := C₀) (π := D) (s := t) (E f) (g : GeneralLinear N₀ F.Carrier)
  let b (i : Fin m) (v : I₀ → ℂ) := segmentLocalFlat.{uF, uV} T₀ n k π i (offsets u i) (offsets v i)
  let e (i : Fin m) (v : I₀ → ℂ) := reversalLocalEval.{uF, uV} T₀ n k π (offsets v) (A v) i
  let X (i : Fin m) : Type (max uF uV) := induced T₀ (S₀ i) (D₀ i) (offsets u i)
  let W (i : Fin m) : Type (max uF uV) := BlockTensor T₀ (S₁ i) (D₁ i)
  let J (i : Fin m) (v : I₀ → ℂ) : X i →ₗ[ℂ] W i := (e i v).comp (b i v)
  let L := @reversalTensorFlatten.{uF, uV} p _ F T₀ m n k π
  have hYeq (v : I₀ → ℂ) : Y v = L (PiTensorProduct.map (fun i => J i v) Z) :=
    @segmentReversalMapInStages_eval_extendParameter.{uF, uV} p _ F T₀ m n k π (offsets u) (offsets v) t (A v) f g
  have hJ (i : Fin m) (x : X i) : IsEntireFamily (fun (v : I₀ → ℂ) => J i v x) :=
    @isEntireFamily_localReversalEval.{uF, uV} p _ F m n k π Q (offsets u) i x
  have htensor := isEntireFamily_tensorMap (V := X) (W := W) J hJ Z
  exact (congrArg IsEntireFamily (funext hYeq)).mpr (htensor.map L)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 2200000 in
include hπ hP hQ in
private theorem segmentReversal_num_eq (u : I₀ → ℂ) :
    (∏ i, (Q i).denAt (offsets u i)) • P.num (parameters u) =
      P.denAt (parameters u) • @reversalNumeratorAt.{uF, uV} p _ F m n k π t Q u := by
  let := F.canonicalTopologicalData.topology
  let r (v : I₀ → ℂ) := permutedParameter (B := B₀) w (parameters v)
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  apply compactRestriction_injective (B := B₁) (π := ρ₁) (r u)
  funext g
  let a := offsets
  let s := parameters
  let z : I₀ → ℂ := fun j => t ((segmentPosition k).symm j).1
  have hs (v : I₀ → ℂ) : s v = v + z := segmentParametersWithOffsets_projection k t v
  let d (v : I₀ → ℂ) := ∏ i, (Q i).denAt (a v i)
  let A (v : I₀ → ℂ) : SegmentLocalReversal.{uF, uV} T₀ n k π (a v) :=
    fun i => (Q i).num (a v i)
  let M (v : I₀ → ℂ) := @segmentReversalMapInStages.{uF, uV} p _ F T₀ m n k π (a v) t
  let Nu := @reversalNumeratorAt.{uF, uV} p _ F m n k π t Q
  let fv (v : I₀ → ℂ) := extendParameter (B := B₀) (π := ρ₀) (s := s u) f (s v)
  have hfv (v : I₀ → ℂ) := compactRestriction_extendParameter (B := B₀) (π := ρ₀) (s := s u) f (s v)
  let C := (compactRestriction (B := B₀) (π := ρ₀) (s := s u) f)
  let X (v : I₀ → ℂ) := (P.chartNumerator (parameterPoint T₀ (s v)) C) g
  let Y := @reversalNumeratorEvaluation.{uF, uV} p _ F m n k π t Q u f g
  let diff (v : I₀ → ℂ) := d v • X v - P.denAt (s v) • Y v
  have hX : IsEntireFamily X := by
    obtain ⟨l, c, e, hc, he⟩ := P.isEntireFamily_chartNumerator C
    refine ⟨l, fun j v => c j (v + z), fun j => e j g, fun j => (hc j).comp_add_const z, ?_⟩
    intro v
    have h := congrFun (he (s v)) g
    change (P.chartNumerator (parameterPoint T₀ (s v)) C) g =
      (∑ j, c j (s v) • e j) g at h
    exact h.trans (by simp only [Finset.sum_apply, Pi.smul_apply, hs v])
  have hd : IsEntire d := IsEntire.finsetProd _ fun i _ =>
    (isEntire_regularEval T₀ (Q i).den).comp_clm (segmentOffsetProjection k i)
  have hPden : IsEntire (fun v => P.denAt (s v)) := by
    have h := (isEntire_regularEval T₀ P.den).comp_add_const z
    refine (show (fun v : I₀ → ℂ => P.denAt (v + z)) = _ from
      funext fun v => congrArg P.denAt (hs v).symm) ▸ h
  have hY : IsEntireFamily Y :=
    @isEntireFamily_segmentReversalEval.{uF, uV} p _ F m n k π t Q u f g
  have hdiff : IsEntireFamily diff := (hX.smul hd).sub (hY.smul hPden)
  have hXnum (v : I₀ → ℂ) (x : induced T₀ B₀ ρ₀ (s v))
      (hx : compactRestriction (B := B₀) (π := ρ₀) (s := s v) x = C) :
      X v = compactRestriction (B := B₁) (π := ρ₁) (s := r v) (P.num (s v) x) g :=
    (congrFun ((P.chart (s v) x).trans
      (congrArg (P.chartNumerator (parameterPoint T₀ (s v))) hx)) g).symm
  obtain ⟨U, hU, hne, hval⟩ :=
    exists_segmentReversal_value_eq_on_open.{uF, uV} k ψ ν n π t hπ P Q hP hQ
  have hzero (v : I₀ → ℂ) (hv : v ∈ U) : diff v = 0 := by
    obtain ⟨hp, hq, hv'⟩ := hval v hv
    let A₀ : SegmentLocalReversal.{uF, uV} T₀ n k π (a v) := fun i => (Q i).value (a v i)
    let c (i : Fin m) := (Q i).denAt (a v i)
    have hn (i : Fin m) : A v i = c i • A₀ i := (Q i).num_eq_smul_value (hq i)
    have hM : Nu v = d v • M v A₀ :=
      (congrArg (M v) (funext hn)).trans
        (segmentReversalMapInStages_smul.{uF, uV} n k π (a v) t A₀ c)
    have hh : d v • P.num (s v) = P.denAt (s v) • Nu v := calc
      _ = d v • (P.denAt (s v) • M v A₀) :=
        congrArg (fun x => d v • x) ((P.num_eq_smul_value hp).trans (congrArg (P.denAt (s v) • ·) hv'))
      _ = P.denAt (s v) • (d v • M v A₀) := smul_comm _ _ _
      _ = _ := congrArg (P.denAt (s v) • ·) hM.symm
    let ev := @reversalCompactEvaluation.{uF, uV} p _ F m n k π t v (fv v) g
    have hi : d v • ev (P.num (s v)) = P.denAt (s v) • ev (Nu v) :=
      (ev.map_smul (d v) (P.num (s v))).symm.trans
        ((congrArg ev hh).trans (ev.map_smul (P.denAt (s v)) (Nu v)))
    have hx : X v = ev (P.num (s v)) := hXnum v (fv v) (hfv v)
    exact sub_eq_zero.mpr ((congrArg (d v • ·) hx).trans hi)
  have h := sub_eq_zero.mp (hdiff.eq_zero_of_eqOn_open hU hne hzero u)
  let ev := @reversalCompactEvaluation.{uF, uV} p _ F m n k π t u f g
  have he : fv u = f := compactRestriction_injective (B := B₀) (π := ρ₀) (s u) (hfv u)
  have hy : Y u = ev (Nu u) :=
    congrArg (fun x : induced T₀ B₀ ρ₀ (s u) =>
      @reversalCompactEvaluation.{uF, uV} p _ F m n k π t u x g (Nu u)) he
  have hx : X u = ev (P.num (s u)) := hXnum u f rfl
  change ev (d u • P.num (s u)) = ev (P.denAt (s u) • Nu u)
  exact (ev.map_smul (d u) (P.num (s u))).trans
    ((congrArg (d u • ·) hx.symm).trans
      (h.trans ((congrArg (P.denAt (s u) • ·) hy).trans (ev.map_smul (P.denAt (s u)) (Nu u)).symm)))

private theorem reversalOffsets_surjective : Function.Surjective (reversalOffsets k) := by
  intro a
  let eval (q : Σ i, Fin (k i + 1)) := a q.1 q.2
  refine ⟨fun j => eval ((segmentPosition k).symm j), ?_⟩
  funext i j
  exact congrArg eval ((segmentPosition k).symm_apply_apply ⟨i, j⟩)

set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 1600000 in
include hπ hP hQ in
/-- At common regular points, simultaneous normalized reversal is induced from
the normalized reversals on the separate segments. -/
theorem segmentReversal_value_eq (a : ∀ i, Fin (k i + 1) → ℂ)
    (hp : P.IsRegularAt (segmentParametersWithOffsets k a t))
    (hq : ∀ i, (Q i).IsRegularAt (a i)) :
    P.value (segmentParametersWithOffsets k a t) =
      segmentReversalMapInStages.{uF, uV} T₀ n k π a t (fun i => (Q i).value (a i)) := by
  obtain ⟨u, rfl⟩ := reversalOffsets_surjective k a
  let d (i : Fin m) := (Q i).denAt (offsets u i)
  let A : SegmentLocalReversal.{uF, uV} T₀ n k π (offsets u) := fun i => (Q i).num (offsets u i)
  let M := @segmentReversalMapInStages.{uF, uV} p _ F T₀ m n k π (offsets u) t
  let Nu := @reversalNumeratorAt.{uF, uV} p _ F m n k π t Q u
  have hn := segmentReversal_num_eq (ψ := ψ) (ν := ν) (n := n) (k := k) (π := π)
    (t := t) (hπ := hπ) (P := P) (Q := Q) (hP := hP) (hQ := hQ) u
  have hd : (∏ i, d i) ≠ 0 := Finset.prod_ne_zero_iff.mpr fun i _ => hq i
  have hsc := segmentReversalMapInStages_smul.{uF, uV} n k π (offsets u) t A (fun i => (d i)⁻¹)
  have hsc' : M (fun i => (Q i).value (offsets u i)) = (∏ i, d i)⁻¹ • Nu :=
    hsc.trans (congrArg (· • Nu) (Finset.prod_inv_distrib (s := Finset.univ) d))
  exact (inv_smul_eq_of_cocycle hn.symm hp hd).trans hsc'.symm

end Continuation

end Langlands.NormalizedIntertwining

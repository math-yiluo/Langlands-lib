import Langlands.Analysis.Meromorphic.ScalarIdentity
import Langlands.Analysis.SeveralComplex.Hartogs.Basic
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.MeasureTheory.Constructions.Polish.Basic
import Mathlib.Topology.ContinuousMap.SecondCountableSpace
import Mathlib.Topology.UniformSpace.CompactConvergence

/-! # Borel measurability of scalar meromorphic continuations -/

noncomputable section

open Filter MeasureTheory Set TopologicalSpace
open scoped Manifold Topology

set_option autoImplicit false

namespace Langlands.Analysis.Meromorphic

open SeveralComplex

local notation "X" n => (Fin n → ℂ)

private theorem differentiableOn_of_locallyUniformLimit (n : ℕ) :
    ∀ {ι : Type*} {l : Filter ι} [l.NeBot] {U : Set (X n)}
      {F : ι → (X n) → ℂ} {f : (X n) → ℂ},
      IsOpen U → TendstoLocallyUniformlyOn F f l U →
      (∀ᶠ j in l, DifferentiableOn ℂ (F j) U) → DifferentiableOn ℂ f U := by
  induction n with
  | zero =>
    intro ι l _ U F f _ _ _ x hx
    exact DifferentiableWithinAt.of_subsingleton (fun y _ z _ => Subsingleton.elim y z)
  | succ n ih =>
    intro ι l _ U F f hU hlim hF x hx
    let e : (ℂ × (X n)) ≃L[ℂ] (X (n + 1)) :=
      (Fin.consLinearEquiv ℂ (fun _ : Fin (n + 1) => ℂ)).toContinuousLinearEquiv
    obtain ⟨A, B, hA, hB, hxA, hxB, hAB⟩ := isOpen_prod_iff.1
      (hU.preimage e.continuous) (e.symm x).1 (e.symm x).2
      (show e.symm x ∈ e ⁻¹' U by simpa using hx)
    have h₁ (w : X n) (hw : w ∈ B) : DifferentiableOn ℂ (fun z => f (e (z, w))) A := by
      let a : ℂ → (X (n + 1)) := fun z => e (z, w)
      have ha : Differentiable ℂ a :=
        e.differentiable.comp (differentiable_id.prodMk (differentiable_const w))
      have hm : MapsTo a A U := fun z hz => hAB ⟨hz, hw⟩
      exact (hlim.comp a hm ha.continuous.continuousOn).differentiableOn
        (hF.mono fun j hj => hj.comp ha.differentiableOn hm) hA
    have h₂ (z : ℂ) (hz : z ∈ A) : DifferentiableOn ℂ (fun w => f (e (z, w))) B := by
      let b : (X n) → (X (n + 1)) := fun w => e (z, w)
      have hb : Differentiable ℂ b :=
        e.differentiable.comp ((differentiable_const z).prodMk differentiable_id)
      have hm : MapsTo b B U := fun w hw => hAB ⟨hz, hw⟩
      exact ih hB (hlim.comp b hm hb.continuous.continuousOn)
        (hF.mono fun j hj => hj.comp hb.differentiableOn hm)
    have hcd : DifferentiableAt ℂ (f ∘ e) (e.symm x) :=
      (differentiableOn_prod_of_separately hA hB h₁ h₂).differentiableAt
        ((hA.prod hB).mem_nhds ⟨hxA, hxB⟩)
    simpa [Function.comp_def] using (hcd.comp x e.symm.differentiable.differentiableAt).differentiableWithinAt

variable {n : ℕ}

private def extendMap {U : Set (X n)} (f : C(U, ℂ)) (z : X n) : ℂ := by
  classical
  exact if hz : z ∈ U then f ⟨z, hz⟩ else 0

@[simp] private theorem extendMap_apply {U : Set (X n)} (f : C(U, ℂ)) {z : X n} (hz : z ∈ U) :
    extendMap f z = f ⟨z, hz⟩ := by
  simp [extendMap, hz]

private theorem isClosed_holomorphicMap {U : Set (X n)} (hU : IsOpen U) :
    IsClosed {f : C(U, ℂ) | DifferentiableOn ℂ (extendMap f) U} := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let s := {f : C(U, ℂ) | DifferentiableOn ℂ (extendMap f) U}
  refine isClosed_iff_clusterPt.mpr fun f hf => ?_
  let l := 𝓝 f ⊓ 𝓟 s
  have : l.NeBot := hf
  have hF : Tendsto (id : C(U, ℂ) → C(U, ℂ)) l (𝓝 f) := inf_le_left
  have hu := ContinuousMap.tendsto_iff_tendstoLocallyUniformly.mp hF
  have hlim : TendstoLocallyUniformlyOn (fun g : C(U, ℂ) => extendMap g) (extendMap f) l U :=
    tendstoLocallyUniformlyOn_iff_tendstoLocallyUniformly_comp_coe.mpr
      (by simpa [Function.comp_def] using hu)
  have he : ∀ᶠ g in l, DifferentiableOn ℂ (extendMap g) U :=
    mem_of_superset (mem_inf_of_right (mem_principal_self s)) fun _ hg => hg
  exact differentiableOn_of_locallyUniformLimit n hU hlim he

private abbrev HolomorphicMap (U : Set (X n)) :=
  {f : C(U, ℂ) | DifferentiableOn ℂ (extendMap f) U}

private theorem holomorphicMap_polish {U : Set (X n)} (hU : IsOpen U) :
    PolishSpace (HolomorphicMap U) := by
  let : LocallyCompactSpace U := hU.locallyCompactSpace
  let : PolishSpace C(U, ℂ) := inferInstance
  exact (isClosed_holomorphicMap hU).polishSpace

private def holomorphicMapOf {U : Set (X n)} (f : (X n) → ℂ) (hf : DifferentiableOn ℂ f U) :
    HolomorphicMap U :=
  ⟨⟨f ∘ Subtype.val, hf.continuousOn.domRestrict⟩,
    hf.congr fun _ hz => extendMap_apply _ hz⟩

@[simp] private theorem holomorphicMapOf_apply {U : Set (X n)} (f : (X n) → ℂ)
    (hf : DifferentiableOn ℂ f U) (z : U) : (holomorphicMapOf f hf).1 z = f z := rfl

private theorem continuous_holomorphicEval {U : Set (X n)} (z : U) :
    Continuous (fun f : HolomorphicMap U => f.1 z) :=
  (continuous_eval_const z).comp continuous_subtype_val

private abbrev LocalFraction (V : Set (X n)) := HolomorphicMap V × HolomorphicMap V

private def IsLocalFraction {U V : Set (X n)} (f : HolomorphicMap U) (a : LocalFraction V) : Prop :=
  (∃ z : V, a.1.1 z ≠ 0) ∧
    ∀ z : (U ∩ V : Set (X n)), a.1.1 ⟨z, z.2.2⟩ * f.1 ⟨z, z.2.1⟩ = a.2.1 ⟨z, z.2.2⟩

variable {ι : Type*} {U : Set (X n)} {B : ι → Set (X n)}

private abbrev MeromorphicCode (U : Set (X n)) (B : ι → Set (X n)) :=
  HolomorphicMap U × (∀ i, ℕ × LocalFraction (B i))

private theorem continuous_code_eval (z : U) :
    Continuous (fun c : MeromorphicCode U B => c.1.1 z) :=
  (continuous_holomorphicEval z).comp continuous_fst

private def validCodes (U : Set (X n)) (B : ι → Set (X n)) : Set (MeromorphicCode U B) :=
  {c | (∀ i, (c.2 i).1 = 1 → IsLocalFraction c.1 (c.2 i).2) ∧
    ∀ k : ℕ, ∃ s : Finset ι, Metric.closedBall (0 : X n) (k : ℝ) ⊆ ⋃ i ∈ s, B i ∧
      ∀ i ∈ s, (c.2 i).1 = 1}

private theorem measurableSet_validCodes [Countable ι]
    [MeasurableSpace (MeromorphicCode U B)] [OpensMeasurableSpace (MeromorphicCode U B)] :
    MeasurableSet (validCodes U B) := by
  have heval (i : ι) : Continuous (fun c : MeromorphicCode U B => c.2 i) :=
    (continuous_apply i).comp continuous_snd
  have hflag (i : ι) : MeasurableSet {c : MeromorphicCode U B | (c.2 i).1 = 1} :=
    (isClosed_eq (heval i).fst continuous_const).measurableSet
  unfold validCodes
  rw [ofPred_and]
  refine MeasurableSet.inter ?_ ?_
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun i => ?_
    have hden (z : B i) : Continuous (fun c : MeromorphicCode U B => (c.2 i).2.1.1 z) :=
      (continuous_holomorphicEval z).comp (heval i).snd.fst
    have hnum (z : B i) : Continuous (fun c : MeromorphicCode U B => (c.2 i).2.2.1 z) :=
      (continuous_holomorphicEval z).comp (heval i).snd.snd
    have hne : IsOpen {c : MeromorphicCode U B | ∃ z : B i, (c.2 i).2.1.1 z ≠ 0} := by
      rw [ofPred_exists]
      exact isOpen_iUnion fun z => isOpen_ne_fun (hden z) continuous_const
    have heq : IsClosed {c : MeromorphicCode U B | ∀ z : (U ∩ B i : Set (X n)),
        (c.2 i).2.1.1 ⟨z, z.2.2⟩ * c.1.1 ⟨z, z.2.1⟩ = (c.2 i).2.2.1 ⟨z, z.2.2⟩} := by
      rw [ofPred_forall]
      exact isClosed_iInter fun z => isClosed_eq
        ((hden ⟨z, z.2.2⟩).mul (continuous_code_eval (B := B) (⟨z.1, z.2.1⟩ : U)))
        (hnum ⟨z, z.2.2⟩)
    exact (hflag i).himp (hne.measurableSet.inter heq.measurableSet)
  · rw [ofPred_forall]
    refine MeasurableSet.iInter fun k => ?_
    rw [ofPred_exists]
    refine MeasurableSet.iUnion fun s => ?_
    classical
    by_cases hs : Metric.closedBall (0 : X n) (k : ℝ) ⊆ ⋃ i ∈ s, B i
    · convert s.measurableSet_biInter (fun i _ => hflag i) using 1
      ext c
      simp [hs]
    · simpa only [hs, false_and, ofPred_false] using
        (MeasurableSet.empty : MeasurableSet (∅ : Set (MeromorphicCode U B)))

private theorem meromorphic_extendMap_of_valid (hU : IsOpen U) (hUd : Dense U)
    (hBo : ∀ i, IsOpen (B i)) (hBc : ∀ i, IsConnected (B i))
    {c : MeromorphicCode U B} (hc : c ∈ validCodes U B) :
    IsMeromorphicOn 𝓘(ℂ, X n) (extendMap c.1.1) U := by
  refine ⟨hU, hUd, isHolomorphicOn_iff_differentiableOn_scalar.mpr c.1.2, fun z => ?_⟩
  obtain ⟨k, hk⟩ := exists_nat_gt ‖z‖
  have hz : z ∈ Metric.closedBall (0 : X n) (k : ℝ) := by
    simpa only [Metric.mem_closedBall, dist_zero_right] using hk.le
  obtain ⟨s, hcov, hs⟩ := hc.2 k
  obtain ⟨i, hi, hzi⟩ := mem_iUnion₂.mp (hcov hz)
  let a := (c.2 i).2
  obtain ⟨⟨w, hw⟩, heq⟩ := hc.1 i (hs i hi)
  refine ⟨B i, hBo i, hBc i, hzi, extendMap a.1.1, extendMap a.2.1,
    a.1.2.mdifferentiableOn, ⟨w, w.2, ?_⟩, isHolomorphicOn_iff_differentiableOn_scalar.mpr a.2.2,
    fun x hx => ?_⟩
  · simpa only [extendMap_apply _ w.2] using hw
  · simpa only [extendMap_apply _ hx.1, extendMap_apply _ hx.2, smul_eq_mul] using heq ⟨x, hx⟩

private theorem exists_validCode
    (hBo : ∀ i, IsOpen (B i))
    (hBasis : ∀ (V : Set (X n)), IsOpen V → ∀ z ∈ V, ∃ i, z ∈ B i ∧ B i ⊆ V)
    {f : (X n) → ℂ} (hf : IsMeromorphicOn 𝓘(ℂ, X n) f U) :
    ∃ c ∈ validCodes U B, ∀ z : U, c.1.1 z = f z := by
  classical
  let f' := holomorphicMapOf f (isHolomorphicOn_iff_differentiableOn_scalar.mp hf.2.2.1)
  let admits (i : ι) := ∃ a : LocalFraction (B i), IsLocalFraction f' a
  have hcov (z : X n) : ∃ i, admits i ∧ z ∈ B i := by
    obtain ⟨V, hVo, hVc, hzV, d, g, hd, hdnz, hg, hdf⟩ := hf.2.2.2 z
    obtain ⟨i, hzi, hBi⟩ := hBasis V hVo z hzV
    have hd' := hd.differentiableOn
    have hg' := isHolomorphicOn_iff_differentiableOn_scalar.mp hg
    have hBiNZ : ∃ w ∈ B i, d w ≠ 0 := by
      by_contra! hzero
      obtain ⟨w, hw, hwd⟩ := hdnz
      exact hwd (differentiableOn_eqOn_zero_of_isPreconnected hd' hVo hVc.2 (hBo i)
        hBi ⟨z, hzi⟩ hzero hw)
    let a : LocalFraction (B i) :=
      (holomorphicMapOf d (hd'.mono hBi), holomorphicMapOf g (hg'.mono hBi))
    refine ⟨i, ⟨a, ?_⟩, hzi⟩
    obtain ⟨w, hw, hwd⟩ := hBiNZ
    refine ⟨⟨⟨w, hw⟩, hwd⟩, fun x => ?_⟩
    simpa only [a, f', holomorphicMapOf_apply, smul_eq_mul] using hdf x ⟨x.2.1, hBi x.2.2⟩
  let zero (i : ι) : HolomorphicMap (B i) :=
    holomorphicMapOf (fun _ => 0) (differentiableOn_const 0)
  let c : MeromorphicCode U B :=
    (f', fun i => if hi : admits i then (1, hi.choose) else (0, zero i, zero i))
  have hflag (i : ι) : (c.2 i).1 = 1 ↔ admits i := by
    by_cases hi : admits i <;> simp [c, hi]
  refine ⟨c, ⟨fun i hi => ?_, fun k => ?_⟩, fun _ => rfl⟩
  · have hi' := (hflag i).mp hi
    simpa only [c, dite_eq_left hi'] using hi'.choose_spec
  · have hu : (Metric.closedBall (0 : X n) (k : ℝ)) ⊆ ⋃ i ∈ {i | admits i}, B i := by
      intro z _
      obtain ⟨i, hi, hzi⟩ := hcov z
      exact mem_iUnion₂.mpr ⟨i, hi, hzi⟩
    have hk : IsCompact (Metric.closedBall (0 : X n) (k : ℝ)) := isCompact_closedBall _ _
    obtain ⟨s, hsa, hsf, hsc⟩ := hk.elim_finite_subcover_image (fun i _ => hBo i) hu
    refine ⟨hsf.toFinset, by simpa only [Finite.mem_toFinset] using hsc, fun i hi => ?_⟩
    exact (hflag i).mpr (hsa (hsf.mem_toFinset.mp hi))

private theorem exists_countable_ball_basis (n : ℕ) :
    ∃ (I : Type) (_ : Countable I) (B : I → Set (X n)),
      (∀ i, IsOpen (B i)) ∧ (∀ i, IsConnected (B i)) ∧
      ∀ V : Set (X n), IsOpen V → ∀ z ∈ V, ∃ i, z ∈ B i ∧ B i ⊆ V := by
  obtain ⟨D, hDc, hDd⟩ := TopologicalSpace.exists_countable_dense (X n)
  have : Countable D := hDc.to_subtype
  let I := D × {q : ℚ // 0 < q}
  let B (i : I) : Set (X n) := Metric.ball i.1.1 (i.2.1 : ℝ)
  refine ⟨I, inferInstance, B, fun _ => Metric.isOpen_ball, fun i => ?_, ?_⟩
  · have hi : 0 < (i.2.1 : ℝ) := by exact_mod_cast i.2.2
    exact (convex_ball i.1.1 (i.2.1 : ℝ)).isConnected ⟨i.1.1, Metric.mem_ball_self hi⟩
  · intro V hV z hz
    obtain ⟨ε, hε, hball⟩ := Metric.isOpen_iff.mp hV z hz
    obtain ⟨a, ha, hza⟩ := hDd.exists_dist_lt z (by linarith : 0 < ε / 4)
    obtain ⟨q, hq₁, hq₂⟩ := exists_rat_btwn (by linarith : ε / 4 < ε / 2)
    have hqpos : 0 < q := by exact_mod_cast (show (0 : ℝ) < (q : ℝ) by linarith)
    refine ⟨(⟨a, ha⟩, ⟨q, hqpos⟩), Metric.mem_ball.mpr (hza.trans hq₁), fun y hy => hball ?_⟩
    have hya : dist y a < (q : ℝ) := hy
    apply Metric.mem_ball.mpr
    calc
      dist y z ≤ dist y a + dist a z := dist_triangle y a z
      _ < ε := by rw [dist_comm a z]; linarith

/-- Scalar meromorphic families with a common open dense holomorphy domain
have measurable slices on that domain if their slices are measurable on a
nonempty open patch in complex coordinates. -/
def ScalarMeromorphicSliceMeasurabilityStatement : Prop :=
  ∀ {n : ℕ} {Y : Type*} [MeasurableSpace Y] {U O : Set (X n)} {f : Y → (X n) → ℂ},
    IsOpen U → Dense U → IsOpen O → O.Nonempty →
    (∀ y, IsMeromorphicOn 𝓘(ℂ, X n) (f y) U) →
    (∀ z ∈ O, Measurable fun y => f y z) →
    ∀ t ∈ U, Measurable fun y => f y t

/-- Countably many chamber values determine the meromorphic continuation.
Lusin separation makes evaluation of the continuation measurable. -/
theorem scalarMeromorphicSliceMeasurability : ScalarMeromorphicSliceMeasurabilityStatement := by
  intro n Y _ U O f hU hUd hO hOne hf hm t ht
  classical
  obtain ⟨I, hIc, B, hBo, hBc, hBasis⟩ := exists_countable_ball_basis n
  let : Countable I := hIc
  let : PolishSpace (HolomorphicMap U) := holomorphicMap_polish hU
  have hlocal (i : I) : PolishSpace (ℕ × LocalFraction (B i)) := by
    let : PolishSpace (HolomorphicMap (B i)) := holomorphicMap_polish (hBo i)
    infer_instance
  let : ∀ i : I, IsCompletelyMetrizableSpace (ℕ × LocalFraction (B i)) :=
    fun i => (hlocal i).toIsCompletelyMetrizableSpace
  let : ∀ i : I, SecondCountableTopology (ℕ × LocalFraction (B i)) :=
    fun i => (hlocal i).toSecondCountableTopology
  let C := MeromorphicCode U B
  let : PolishSpace C := inferInstance
  let : MeasurableSpace C := borel C
  let : BorelSpace C := ⟨rfl⟩
  let V := O ∩ U
  obtain ⟨S, hSc, hSd⟩ := TopologicalSpace.exists_countable_dense V
  let : Countable S := hSc.to_subtype
  let evalPatch (c : C) (z : V) := c.1.1 ⟨z, z.2.2⟩
  have hcPatch (c : C) : Continuous (evalPatch c) :=
    c.1.1.continuous.comp (continuous_subtype_val.subtype_mk fun z => z.2.2)
  let sample (c : C) (s : S) := evalPatch c s.1
  have hsample : Continuous sample := continuous_pi fun s =>
    continuous_code_eval (B := B) (⟨s.1.1, s.1.2.2⟩ : U)
  let output (c : C) := c.1.1 ⟨t, ht⟩
  have houtput : Continuous output := continuous_code_eval ⟨t, ht⟩
  have huniq {c d : C} (hc : c ∈ validCodes U B) (hd : d ∈ validCodes U B)
      (heq : sample c = sample d) : output c = output d := by
    have heqPatch : evalPatch c = evalPatch d :=
      Continuous.ext_on hSd (hcPatch c) (hcPatch d) fun z hz => congrFun heq ⟨z, hz⟩
    have hcM := meromorphic_extendMap_of_valid hU hUd hBo hBc hc
    have hdM := meromorphic_extendMap_of_valid hU hUd hBo hBc hd
    have heqM := hcM.eqOn_of_eqOn_open hdM hO hOne (by
      intro z hz
      simpa only [extendMap_apply _ hz.2.1, extendMap_apply _ hz.2.2] using
        congrFun heqPatch (⟨z, hz.1, hz.2.1⟩ : V))
    simpa only [output, extendMap_apply _ ht] using heqM ⟨ht, ht⟩
  let initial (y : Y) (s : S) := f y (s.1 : X n)
  have hinitial : Measurable initial := Measurable.of_eval fun s => hm _ s.1.2.1
  intro A hA
  let P := validCodes U B ∩ output ⁻¹' A
  let Q := validCodes U B ∩ output ⁻¹' Aᶜ
  have hvalid : MeasurableSet (validCodes U B) := measurableSet_validCodes
  have hP : MeasurableSet P := hvalid.inter (houtput.measurable hA)
  have hQ : MeasurableSet Q := hvalid.inter (houtput.measurable hA.compl)
  have hdisj : Disjoint (sample '' P) (sample '' Q) := by
    refine Set.disjoint_left.mpr ?_
    rintro _ ⟨c, hc, rfl⟩ ⟨d, hd, heq⟩
    apply hd.2
    rw [huniq hd.1 hc.1 heq]
    exact hc.2
  obtain ⟨W, hPW, hQW, hW⟩ :=
    (hP.analyticSet.image_of_continuous hsample).measurablySeparable
      (hQ.analyticSet.image_of_continuous hsample) hdisj
  have hpre : (fun y => f y t) ⁻¹' A = initial ⁻¹' W := by
    ext y
    obtain ⟨c, hc, heval⟩ := exists_validCode hBo hBasis (hf y)
    have hs : sample c = initial y := funext fun s => heval ⟨s.1, s.1.2.2⟩
    have ht' : output c = f y t := heval ⟨t, ht⟩
    change f y t ∈ A ↔ initial y ∈ W
    rw [← hs, ← ht']
    constructor
    · intro hcA
      exact hPW ⟨c, ⟨hc, hcA⟩, rfl⟩
    · intro hcW
      by_contra hcA
      exact Set.disjoint_left.mp hQW ⟨c, ⟨hc, hcA⟩, rfl⟩ hcW
  rw [hpre]
  exact hinitial hW

end Langlands.Analysis.Meromorphic

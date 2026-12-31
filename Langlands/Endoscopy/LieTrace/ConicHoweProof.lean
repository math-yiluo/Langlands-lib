import Langlands.Endoscopy.LieTrace.ConicGermReduction
import Langlands.Endoscopy.LieTrace.OrbitalHoweProof
import Langlands.Endoscopy.Tempered.ShellDescentProof

/-! # Howe bounds for sequences with covariance at each fixed level -/

noncomputable section
namespace Langlands.Endoscopy.LieTrace
open HarmonicAnalysis Filter Set Module LieAlgebra ConicGerm
open scoped _root_.Topology

namespace ConicHowe

section Cone
open Langlands.Algebra
variable {F : Type} [Field F] [CharZero F]

private lemma triple_of_derived {L : Type*} [LieRing L] [LieAlgebra F L] [FiniteDimensional F L]
    [HasCentralRadical F L] {z : L} (hz : z ≠ 0) (hd : z ∈ derivedSeries F L 1)
    (hn : IsNilpotent (ad F L z)) : ∃ h f : L, IsSl2Triple h z f := by
  have hr := HasCentralRadical.radical_eq_center (R := F) (L := L)
  have : IsKilling F (L ⧸ LieAlgebra.center F L) := isKilling_centerQuotient hr
  have : IsKilling F (derivedSeries F L 1) := isKilling_derived_of_radical_eq_center hr
  let w : derivedSeries F L 1 := ⟨z, hd⟩
  have hw : w ≠ 0 := fun he => hz (congrArg Subtype.val he)
  have hw' := (isNilpotent_ad_iff_derivedPart (K := F) (w : L)).mp hn
  rw [derivedPart_coe] at hw'
  obtain ⟨h, f, hsl⟩ := jacobsonMorozov w hw hw'
  refine ⟨h, f, fun he => hsl.h_ne_zero (Subtype.ext he), ?_, ?_, ?_⟩
  · exact congrArg Subtype.val hsl.lie_e_f
  · exact congrArg Subtype.val hsl.lie_h_e_nsmul
  · exact congrArg Subtype.val hsl.lie_h_f_nsmul

attribute [local instance 100] LieRing.ofAssociativeRing

/-- Rational triples describe the adjoint-nilpotent locus of the derived ideal. -/
lemma mem_tripleCone_iff (F : Type) [Field F] [CharZero F] {Y : Type} [LieRing Y]
    [LieAlgebra F Y] [FiniteDimensional F Y] [HasCentralRadical F Y] (z : Y) :
    z ∈ tripleCone Y ↔ z ∈ (derivedSeries F Y 1 : Submodule F Y) ∧ IsNilpotent (ad F Y z) := by
  constructor
  · rintro (rfl | ⟨h, f, ht⟩)
    · exact ⟨Submodule.zero_mem _, by rw [map_zero]; exact ⟨1, pow_one _⟩⟩
    constructor
    · have hmem : ⁅h, z⁆ ∈ (derivedSeries F Y 1 : Submodule F Y) := by
        rw [coe_derivedSeries_one_eq]
        exact Submodule.subset_span ⟨h, z, rfl⟩
      rw [ht.lie_h_e_smul F] at hmem
      simpa only [inv_smul_smul₀ (two_ne_zero (α := F))] using
        (derivedSeries F Y 1 : Submodule F Y).smul_mem (2 : F)⁻¹ hmem
    · apply Sl2Weights.raise_nilpotent (H := ad F Y h)
      apply eq_add_of_sub_eq'
      rw [← Ring.lie_def, ← LieHom.map_lie, ht.lie_h_e_smul F, map_smul]
  · rintro ⟨hd, hn⟩
    exact or_iff_not_imp_left.mpr fun hz => triple_of_derived hz hd hn

/-- Closedness follows from the center projection and the adjoint characteristic coefficients. -/
lemma isClosed_tripleCone (F : Type) [Field F] [CharZero F] [TopologicalSpace F]
    [IsTopologicalRing F] [T2Space F] (Y : Type) [LieRing Y] [LieAlgebra F Y]
    [FiniteDimensional F Y] [HasCentralRadical F Y] [TopologicalSpace Y]
    [IsModuleTopology F Y] [T2Space Y] : IsClosed (tripleCone Y) := by
  classical
  have := IsModuleTopology.isTopologicalAddGroup F Y
  have := IsModuleTopology.toContinuousSMul F Y
  let b := Module.finBasis F Y
  let P := (center F Y : Submodule F Y).subtype.comp (centerDerivedProjection (k := F))
  have he : tripleCone Y = {z | P z = 0} ∩ ⋂ i, ⋂ (_ : i < finrank F Y),
      {z | MvPolynomial.eval (b.repr z) (adjointCharacteristicCoefficient b i) = 0} := by
    ext z
    simp only [mem_tripleCone_iff F, mem_inter_iff, mem_ofPred_eq, mem_iInter,
      forall_eval_adjointCharacteristicCoefficient_eq_zero_iff, P, LinearMap.comp_apply,
      Submodule.subtype_apply, Submodule.coe_eq_zero, centerDerivedProjection_apply_eq_zero_iff]
  rw [he]
  have hb : Continuous (fun x => (b.repr x : _ → F)) :=
    continuous_pi fun j => IsModuleTopology.continuous_of_linearMap (b.coord j)
  exact (isClosed_eq (IsModuleTopology.continuous_of_linearMap P) continuous_const).inter
    (isClosed_iInter fun i => isClosed_iInter fun _ =>
      isClosed_eq ((adjointCharacteristicCoefficient b i).continuous_eval.comp hb) continuous_const)

end Cone

section Geometry
variable {Y : Type} [LieRing Y]

private def complexity (F : Type) [Field F] [LieAlgebra F Y] [FiniteDimensional F Y] (x : Y) : ℕ := by
  classical
  exact if x ∈ tripleCone Y then finrank F Y - finrank F (ad F Y x).range + 1
    else 0

variable (F : Type) [Field F] [LieAlgebra F Y] [FiniteDimensional F Y]

private lemma null_of_pos {x : Y} (h : 0 < complexity F x) : x ∈ tripleCone Y := by
  by_contra hn
  simp [complexity, hn] at h

private lemma complexity_drop {x y : Y} (hx : x ∈ tripleCone Y)
    (h : finrank F (ad F Y x).range < finrank F (ad F Y y).range) :
    complexity F y < complexity F x := by
  have := Submodule.finrank_le (ad F Y y).range
  unfold complexity
  rw [ite_eq_left hx]
  split <;> omega

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [TopologicalSpace Y] [IsModuleTopology F Y]

private lemma open_lower (hcl : IsClosed (tripleCone Y)) (z : Y) (hz : 0 < complexity F z) :
    IsOpen {w : Y | w ≠ 0 ∧ complexity F w < complexity F z} := by
  have : T2Space Y := t2Space_of_finiteDimensional F Y
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T1Space Y := T2Space.t1Space
  have hn := null_of_pos F hz
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨hx, h⟩
  refine inter_mem (isOpen_ne.mem_nhds hx) ?_
  by_cases hnx : x ∈ tripleCone Y
  · obtain ⟨W, hW⟩ := (ad F Y x).range.exists_isCompl
    filter_upwards [eventually_adjointRange_compl hW] with y hy
    change complexity F y < _
    apply complexity_drop F hn
    simp only [complexity, ite_eq_left hn, ite_eq_left hnx] at h
    have := hy.1
    omega
  · filter_upwards [hcl.isOpen_compl.mem_nhds hnx] with y hy
    change y ∉ tripleCone Y at hy
    change complexity F y < _
    simpa only [complexity, ite_eq_right hy] using hz

end Geometry

section Analytic
open Asymptotics NormedSpace Metric HarmonicAnalysis.UnitConjugation
variable {F : Type} [NontriviallyNormedField F] [CompleteSpace F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y] [FiniteDimensional F Y]
  (Γ : Set (Y ≃ₜ+ Y)) (M : CosetLevel Y)
  {z : Y} {d : Y →L[F] Y} {A : Y → Y →L[F] Y}
  (h0 : A 0 = 1)
  (ha : ∀ᶠ x in 𝓝 0, (∃ k, LevelSymmetry Γ M k ∧ ∀ y, k y = A x y) ∧
    (∃ k, LevelSymmetry Γ M k ∧ ∀ y, k (A x y) = y))
  (hd : HasStrictFDerivAt (fun p : Y × Y => A p.2 p.1)
    (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) (z, 0))

include h0 ha hd in
private theorem slice (W : Submodule F Y) (hc : IsCompl d.toLinearMap.range W)
    (U : Set Y) (hU : U ∈ 𝓝 0) :
    ∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧ k y ∈ (fun w => z + w) '' ((W : Set Y) ∩ U) := by
  have := FiniteDimensional.complete F Y
  have := FiniteDimensional.complete F W
  let J := W.subtypeL.prodMap (ContinuousLinearMap.id F Y)
  let j := fun p : W × Y => (z + (p.1 : Y), p.2)
  have hj : HasStrictFDerivAt j J (0, 0) := by
    have h := J.hasStrictFDerivAt (x := ((0 : W), (0 : Y)))
    have hj' : j = fun p => (z, (0 : Y)) + J p := by
      funext p
      exact Prod.ext rfl (zero_add p.2).symm
    rw [hj']
    exact h.const_add (z, (0 : Y))
  let f := fun p : W × Y => A p.2 (z + (p.1 : Y))
  have hj0 : j (0, 0) = (z, 0) := by simp [j]
  rw [← hj0] at hd
  have hf := hd.comp (x := (0, 0)) hj
  have hf0 : f (0, 0) = z := by simp [f, h0]
  have hmap : map f (𝓝 (0, 0)) = 𝓝 z := by
    refine (hf.map_nhds_eq_of_surj ?_).trans (congrArg nhds hf0)
    apply LinearMap.range_eq_top.mpr
    intro x
    obtain ⟨_, ⟨v, rfl⟩, w, hw, rfl⟩ := Submodule.mem_sup.mp
      (show x ∈ d.toLinearMap.range ⊔ W by rw [hc.sup_eq_top]; exact Submodule.mem_top)
    exact ⟨(⟨w, hw⟩, v), add_comm w (d v)⟩
  rw [← hmap, eventually_map]
  have hfst : Tendsto (fun p : W × Y => (p.1 : Y)) (𝓝 (0, 0)) (𝓝 0) :=
    (continuous_subtype_val.comp continuous_fst).tendsto' _ _ rfl
  have hsnd : Tendsto (fun p : W × Y => p.2) (𝓝 (0, 0)) (𝓝 0) := continuousAt_snd
  filter_upwards [hfst.eventually hU, hsnd.eventually ha] with p hp hk
  obtain ⟨k, hkm, hk⟩ := hk.2
  exact ⟨k, hkm, p.1, ⟨p.1.property, hp⟩, (hk _).symm⟩

omit [CompleteSpace F] [FiniteDimensional F Y] in
include h0 ha hd in
private theorem shift (v : Y) :
    ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ s ∈ U, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + a • (d v + m) := by
  let q := fun p : Y × F => ((p.1, p.2 • v), (p.1, (0 : Y)))
  have hq : Tendsto q (𝓝 (z, 0)) (𝓝 ((z, 0), (z, 0))) := by
    apply Continuous.tendsto' (by unfold q; fun_prop)
    simp [q]
  let r := fun p : Y × F => A (p.2 • v) p.1 - p.1 - p.2 • d v
  have hr : r =o[𝓝 (z, 0)] fun p : Y × F => p.2 := by
    have hb : (fun p : Y × F => ((0 : Y), p.2 • v)) =O[𝓝 (z, 0)] fun p => p.2 := by
      apply isBigO_of_le' _ (c := ‖v‖)
      intro p
      simp [Prod.norm_def, norm_smul, mul_comm]
      positivity
    refine IsLittleO.trans_isBigO ?_ hb
    simpa [Function.comp_def, q, h0, r, Prod.mk_sub_mk] using hd.isLittleO.comp_tendsto hq
  have he' : Tendsto (fun p : Y × F => p.2 • v) (𝓝 (z, 0)) (𝓝 0) :=
    (continuous_snd.smul continuous_const).tendsto' _ _ (zero_smul F v)
  have hm := hr.tendsto_inv_smul_nhds_zero.eventually
    (M.isOpen.eventually_mem M.group.zero_mem)
  obtain ⟨U, hU, B, hB, hUB⟩ := mem_nhds_prod_iff.mp
    (hm.and (he'.eventually ha))
  refine ⟨U, hU, ?_⟩
  filter_upwards [hB] with a ha
  intro s hs
  obtain ⟨hm', ⟨k, hk, hke⟩, _⟩ := hUB (show (s, a) ∈ U ×ˢ B from ⟨hs, ha⟩)
  refine ⟨k, hk, a⁻¹ • r (s, a), hm', ?_⟩
  rw [hke]
  by_cases h : a = 0
  · simp [h, h0]
  · rw [smul_add, smul_inv_smul₀ h]
    dsimp [r]
    abel

variable [IsUltrametricDist F] [CharZero F]

omit [IsUltrametricDist F] in
private lemma exp_sum {D : Y →L[F] Y}
    (hd : D ∈ eball 0 (expSeries F (Y →L[F] Y)).radius) (x : Y) :
    HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((D.toLinearMap ^ n) x)) (exp D x) := by
  have := FiniteDimensional.complete F Y
  let g := ContinuousLinearMap.apply F Y x
  simpa only [Function.comp_def, map_smul, g, ContinuousLinearMap.apply_apply,
    ← ContinuousLinearMap.toLinearMap_pow, ContinuousLinearMap.coe_coe] using
    (expSeries_hasSum_exp_of_mem_ball' D hd).map g g.continuous

/-- Both signs of the exponential preserve the level for small parameters. -/
private lemma near_exp (b : Y →L[F] Y →L[F] Y)
    (hb : ∀ᶠ x in 𝓝 (0 : Y), ∃ k ∈ Γ, ∀ y, k y = exp (b x) y) :
    ∀ᶠ x in 𝓝 0, (∃ k, LevelSymmetry Γ M k ∧ ∀ y, k y = exp ((-b) x) y) ∧
      (∃ k, LevelSymmetry Γ M k ∧ ∀ y, k (exp ((-b) x) y) = y) := by
  have := FiniteDimensional.complete F Y
  have hball : ∀ᶠ x in 𝓝 0, b x ∈ eball 0 (expSeries F (Y →L[F] Y)).radius := by
    have h := b.continuous.tendsto (0 : Y)
    rw [map_zero] at h
    exact h (eball_mem_nhds _ (exponentialPositiveRadius F _))
  have hc : ContinuousAt (fun x => exp (b x)) 0 :=
    (LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp b).continuousAt
  have hm : ∀ᶠ x in 𝓝 0, ∀ y ∈ (M.group : Set Y), exp (b x) y ∈ M.group := by
    apply M.isCompact.eventually_forall_of_forall_eventually
    intro y hy
    have hf : ContinuousAt (fun p : Y × Y => exp (b p.1)) (0, y) :=
      hc.comp (x := (0,y)) (f := Prod.fst) continuousAt_fst
    exact (hf.clm_apply continuousAt_snd) (M.isOpen.mem_nhds (by simpa using hy))
  have hn : Tendsto (fun x : Y => -x) (𝓝 0) (𝓝 0) := by simpa using continuous_neg.tendsto (0 : Y)
  filter_upwards [hb, hn.eventually hb, hball, hn.eventually hball, hm, hn.eventually hm]
    with x hx hx' hd hd' hy hy'
  obtain ⟨k, hk, he⟩ := hx
  obtain ⟨l, hl, he'⟩ := hx'
  have hil (y : Y) : k (l y) = y := by
    rw [he, he', ← mul_apply_eq_comp, map_neg]
    rw [map_neg] at hd'
    rw [← exp_add_of_commute_of_mem_ball (Commute.refl _).neg_right hd hd', add_neg_cancel,
      exp_zero, one_apply_eq_self]
  have hik (y : Y) : l (k y) = y := k.injective (hil _)
  have hkm (y : Y) (h : y ∈ M.group) : k y ∈ M.group := he y ▸ hy y h
  have hlm (y : Y) (h : y ∈ M.group) : l y ∈ M.group := he' y ▸ hy' y h
  have hK : LevelSymmetry Γ M k := ⟨hk, Subset.antisymm (image_subset_iff.mpr hkm)
    (fun y h => ⟨l y, hlm y h, hil y⟩)⟩
  have hL : LevelSymmetry Γ M l := ⟨hl, Subset.antisymm (image_subset_iff.mpr hlm)
    (fun y h => ⟨k y, hkm y h, hik y⟩)⟩
  have e (y : Y) : l y = exp ((-b) x) y := by rw [he', map_neg]; rfl
  exact ⟨⟨l, hL, e⟩, k, hK, fun y => by rw [← e, hil]⟩

end Analytic

section Patch
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]

/-- A compact patch as in `SliceAt`, with separate covariance for the dilation. -/
private def Patch (R : ℕ → Distribution V) (Γ : Set (V ≃ₜ+ V))
    (d : ℕ → V ≃ₜ+ V) (r : V → ℕ) (z : V) (L : CosetLevel V) : Prop :=
  ∃ (M E E' : CosetLevel V) (g : V ≃ₜ+ V) (S : Set V),
    M.group ≤ L.group ∧ M.group ≤ E.group ∧ M.group ≤ E'.group ∧
    (∃ c : ℂ, LevelCovariance R {(⇑g, c)}) ∧ (∀ n x, d n (g x) = g (d n x)) ∧
    g '' (E.group : Set V) = E'.group ∧ IsCompact S ∧
    (∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry Γ M k ∧ k y ∈ S) ∧
    (∀ t ∈ E.group, ∀ᶠ n in atTop, ∀ s ∈ S, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + d (n + 1) (t + m)) ∧
    ∀ s ∈ S, (d 1).symm (g s) = z ∨
      ((d 1).symm (g s) ≠ 0 ∧ r ((d 1).symm (g s)) < r z)

end Patch

section Lie
open NormedSpace HarmonicAnalysis.UnitConjugation
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y] [ContinuousSMul F Y]

/-- Keep track of the common family for the two uses of small exponentials. -/
private def small (F : Type) [Field F] [LieAlgebra F Y] (G : Set ((Y → Y) × ℂ)) :
    Set (Y ≃ₜ+ Y) := {k | (⇑k, (1 : ℂ)) ∈ G ∧ ∀ a : F, ∀ y : Y, k (a • y) = a • k y}

variable [CharZero F] {G : Set ((Y → Y) × ℂ)}

private def ContainsExp (F : Type) [Field F] [LieAlgebra F Y] (G : Set ((Y → Y) × ℂ)) : Prop :=
  ∀ᶠ x in 𝓝 (0 : Y), ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ y, HasSum (fun n : ℕ => (n.factorial : F)⁻¹ • ((ad F Y x ^ n) y)) (g y)) ∧
    (⇑g, (1 : ℂ)) ∈ G

set_option maxHeartbeats 1200000 in
/-- The strict derivative of `(y,x) ↦ exp(-ad x)y` gives the transverse chart
and the shifts in orbit directions, with symmetries preserving `M`. -/
private lemma actions (hG : ContainsExp F G) (z : Y) (M : CosetLevel Y) :
    (∀ W : Submodule F Y, IsCompl (ad F Y z).range W →
      ∀ U ∈ 𝓝 (0 : Y), ∀ᶠ y in 𝓝 z, ∃ k, LevelSymmetry (small F G) M k ∧
        k y ∈ (fun w => z + w) '' ((W : Set Y) ∩ U)) ∧
    (∀ t ∈ (ad F Y z).range, ∃ U ∈ 𝓝 z, ∀ᶠ a : F in 𝓝 0, ∀ s ∈ U,
      ∃ k, LevelSymmetry (small F G) M k ∧ ∃ m ∈ M.group, k s = s + a • (t + m)) := by
  classical
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let d := (Module.finBasis F Y).equivFun
  let e : Y ≃ₜ (Fin (Module.finrank F Y) → F) :=
    { d.toEquiv with
      continuous_toFun := IsModuleTopology.continuous_of_linearMap d.toLinearMap
      continuous_invFun := IsModuleTopology.continuous_of_linearMap d.symm.toLinearMap }
  let n := NormedAddCommGroup.induced Y _ d d.injective
  let m := n.toMetricSpace.replaceTopology e.isEmbedding.eq_induced
  let nY : NormedAddCommGroup Y := { n with toMetricSpace := m, dist_eq := n.dist_eq }
  let : NormedSpace F Y := ⟨fun c x => by
    change ‖d (c • x)‖ ≤ ‖c‖ * ‖d x‖
    rw [map_smul, norm_smul]⟩
  have := FiniteDimensional.complete F Y
  let : LieRing (Module.End F Y) := LieRing.ofAssociativeRing
  let b : Y →L[F] Y →L[F] Y :=
    (LinearMap.toContinuousLinearMap.toLinearMap.comp (ad F Y).toLinearMap).toContinuousLinearMap
  have hb : ∀ᶠ x in 𝓝 (0 : Y), ∃ k ∈ small F G, ∀ y, k y = exp (b x) y := by
    have h := b.continuous.tendsto (0 : Y)
    rw [map_zero] at h
    filter_upwards [hG, h (Metric.eball_mem_nhds _ (exponentialPositiveRadius F (Y →L[F] Y)))]
      with x hx hd
    obtain ⟨g, hg, hmem⟩ := hx
    exact ⟨Howe.additive g.toLinearEquiv, ⟨hmem, fun a y => map_smul g a y⟩,
      fun y => (hg y).unique (exp_sum hd y)⟩
  let A := fun x => exp ((-b) x)
  have h0 : A 0 = 1 := by simp [A]
  have ha := near_exp (small F G) M b hb
  have hd : HasStrictFDerivAt (fun p : Y × Y => A p.2 p.1)
      (ContinuousLinearMap.fst F Y Y + b z ∘L ContinuousLinearMap.snd F Y Y) (z, 0) := by
    have h := (LieKernel.WeylExpChart.hasStrictFDerivAt_exp_comp (-b)).comp
      (z, (0 : Y)) (hasStrictFDerivAt_snd (𝕜 := F))
    refine (h.clm_apply hasStrictFDerivAt_fst).congr_fderiv ?_
    apply ContinuousLinearMap.ext
    intro p
    change A 0 p.1 + (-b) p.2 z = p.1 + b z p.2
    rw [h0, one_apply_eq_self]
    change p.1 + -⁅p.2, z⁆ = p.1 + ⁅z, p.2⁆
    rw [lie_skew]
  refine ⟨slice _ M h0 ha hd, ?_⟩
  rintro _ ⟨v, rfl⟩
  exact shift _ M h0 ha hd v

open Howe

private def shrink (t : Fˣ) (n : ℕ) : Y ≃ₜ+ Y :=
  Howe.additive (LinearEquiv.smulOfUnit (M := Y) ((t ^ 2) ^ n))

omit [CharZero F] [FiniteDimensional F Y] in
private lemma shrink_apply (t : Fˣ) (n : ℕ) (x : Y) :
    shrink t n x = (t.val ^ 2) ^ n • x := by
  change (((t ^ 2) ^ n : Fˣ) : F) • x = _
  rw [Units.val_pow_eq_pow_val, Units.val_pow_eq_pow_val]

omit [CharZero F] [FiniteDimensional F Y] in
private lemma shrink_succ (t : Fˣ) (n : ℕ) (x : Y) :
    shrink t (n + 1) x = shrink t 1 (shrink t n x) := by
  rw [shrink_apply, shrink_apply, shrink_apply, pow_one, pow_succ', smul_smul]

omit [CharZero F] [FiniteDimensional F Y] in
private lemma shrink_zero {t : Fˣ} (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) (x : Y) :
    Tendsto (fun n => shrink t n x) atTop (𝓝 0) := by
  simpa only [shrink_apply, zero_smul] using (scales_tendsto ht).smul_const x

private def TripleActions (F : Type) [Field F] [LieAlgebra F Y] (R : ℕ → Distribution Y) : Prop :=
  ∀ h z w : Y, IsSl2Triple h z w → ∀ t : Fˣ, ∃ g : Y ≃ₗ⁅F⁆ Y,
    (∀ (y : Y) (m : ℤ), ⁅h,y⁆ = (m : F) • y → g y = ((t : F) ^ m) • y) ∧
    ∃ c : ℂ, ‖c‖ = 1 ∧ LevelCovariance R {(⇑g, c)}

omit [FiniteDimensional F Y] [CharZero F] in
/-- The inverse action contracts normal coordinates and preserves the tangent space. -/
private lemma dilate {R : ℕ → Distribution Y} (hR : TripleActions F R)
    {h z f : Y} (ht : IsSl2Triple h z f) (t : Fˣ)
    {W : Submodule F Y} (b : Basis (Fin (finrank F W)) F W)
    (m : Fin (finrank F W) → ℕ)
    (hb : ∀ i, ⁅h, (b i : Y)⁆ = (-(m i : F)) • (b i : Y)) :
    ∃ g : Y ≃ₗ[F] Y, (∃ c : ℂ, LevelCovariance R {(⇑(additive g), c)}) ∧ g z = t.val ^ 2 • z ∧
      (∀ x ∈ (ad F Y z).range, g.symm x ∈ (ad F Y z).range) ∧
      (∀ i, g.symm (b i : Y) = t.val ^ m i • (b i : Y)) ∧
      (∀ x ∈ W, g x ∈ W) := by
  obtain ⟨e, ha, c, _, hc⟩ := hR h z f ht t
  have he : e z = t.val ^ 2 • z := by
    simpa only [Int.cast_ofNat, zpow_ofNat] using! ha z 2 (by
      rw [Int.cast_ofNat, ht.lie_h_e_smul F])
  have hbi (i) : e (b i : Y) = (t.val ^ m i)⁻¹ • (b i : Y) := by
    simpa only [zpow_neg, zpow_natCast] using! ha (b i) (-(m i : ℤ)) (by
      rw [Int.cast_neg, Int.cast_natCast, hb])
  refine ⟨e.toLinearEquiv, ⟨c, hc⟩, he, ?_, ?_, ?_⟩
  · rintro _ ⟨v, rfl⟩
    refine ⟨(t.val ^ 2)⁻¹ • e.symm v, ?_⟩
    apply e.injective
    change e ⁅z, _⁆ = e (e.symm ⁅z, v⁆)
    rw [e.map_lie, he, map_smul, e.apply_symm_apply, e.apply_symm_apply, smul_lie,
      lie_smul, smul_inv_smul₀ (pow_ne_zero 2 t.ne_zero)]
  · intro i
    apply e.injective
    change e (e.symm _) = _
    rw [e.apply_symm_apply, map_smul]
    change _ = _ • e (b i)
    rw [hbi, smul_inv_smul₀ (pow_ne_zero _ t.ne_zero)]
  · intro x hx
    let v : W := ⟨x, hx⟩
    have hx' : x = ∑ i, b.repr v i • (b i : Y) := by
      simpa only [map_sum, map_smul, Submodule.subtype_apply] using
        (congrArg W.subtype (b.sum_repr v)).symm
    change e x ∈ W
    rw [hx', map_sum]
    refine W.sum_mem fun i _ => ?_
    rw [map_smul, hbi]
    exact W.smul_mem _ (W.smul_mem _ (b i).property)

omit [ContinuousSMul F Y] [CharZero F] in
/-- Strict rank growth on the affine slice gives a neighborhood of descent. -/
private lemma slice_lower {z : Y} (hz : z ≠ 0)
    (hn : z ∈ tripleCone Y) {W : Submodule F Y}
    (hr : ∀ᶠ w in 𝓝 (0 : Y), w ∈ W → w ≠ 0 →
      (∃ h' f' : Y, IsSl2Triple h' (z + w) f') →
        finrank F (ad F Y z).range < finrank F (ad F Y (z + w)).range) :
    ∀ᶠ w in 𝓝 (0 : Y), w ∈ W → z + w = z ∨
      (z + w ≠ 0 ∧ complexity F (z + w) < complexity F z) := by
  have : T2Space Y := t2Space_of_finiteDimensional F Y
  have : T1Space Y := T2Space.t1Space
  have hne : ∀ᶠ w in 𝓝 (0 : Y), z + w ≠ 0 := by
    exact (((continuous_const (y := z)).add continuous_id).tendsto (0 : Y)).eventually
      (show ∀ᶠ y in 𝓝 (z + 0), y ≠ 0 from isOpen_ne.mem_nhds (by simpa using hz))
  filter_upwards [hr, hne] with w hw hwz hwW
  by_cases hw0 : w = 0
  · exact Or.inl (by rw [hw0, add_zero])
  refine Or.inr ⟨hwz, ?_⟩
  by_cases h : z + w ∈ tripleCone Y
  · exact complexity_drop F hn (hw hwW hw0 (Or.resolve_left h hwz))
  simp [complexity, h, hn]

/-- Only finitely many tangent vectors matter, even though the threshold in
scale for each vector is allowed to be different. -/
private lemma shift_patch (hG : ContainsExp F G)
    {t : Fˣ} (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) (z : Y)
    (M E : CosetLevel Y) (s : Finset (ad F Y z).range)
    (hcover : ∀ x ∈ E.group, ∃ y ∈ s, (y : Y) - x ∈ M.group) :
    ∃ U ∈ 𝓝 z, ∀ x ∈ E.group, ∀ᶠ n in atTop, ∀ y ∈ U, ∃ k,
      LevelSymmetry (small F G) M k ∧ ∃ m ∈ M.group,
        k y = y + shrink t (n + 1) (x + m) := by
  choose U hU hshift using fun i : s =>
    (actions hG z M).2 i.val.val i.val.property
  refine ⟨⋂ i, U i, iInter_mem.mpr hU, fun x hx => ?_⟩
  obtain ⟨v, hv, hvm⟩ := hcover x hx
  let i : s := ⟨v, hv⟩
  filter_upwards [((scales_tendsto ht).comp (tendsto_add_atTop_nat 1)).eventually (hshift i)]
    with n hn y hy
  obtain ⟨k, hk, m, hm, he⟩ := hn y (mem_iInter.mp hy i)
  refine ⟨k, hk, v.val - x + m, M.group.add_mem hvm hm, ?_⟩
  rw [shrink_apply, show x + (v.val - x + m) = v.val + m by abel]
  exact he

/-- A compact patch can be taken small both before shifting and after dilation. -/
private lemma make_slice {R : ℕ → Distribution Y} (hG : ContainsExp F G)
    (hR : TripleActions F R) {t : Fˣ} (hp : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (z : Y) (hz : z ≠ 0) (hpos : 0 < complexity F z) (L : CosetLevel Y) :
    Patch R (small F G) (shrink t) (complexity F) z L := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T1Space F := T2Space.t1Space
  have : T2Space Y := t2Space_of_finiteDimensional F Y
  have : LocallyCompactSpace Y := locallyCompactSpace_of_finiteDimensional F Y
  have hn := null_of_pos F hpos
  obtain ⟨h, f, htr⟩ := Or.resolve_left hn hz
  obtain ⟨W, hW, ⟨b, m, hb⟩, hRank⟩ := normalSlice (k := F) htr
  obtain ⟨g, hg, hgz, hgT, hgb, hgW⟩ := dilate hR htr t b m hb
  obtain ⟨M, E, E', s, hML, hME, hME', hEE', hcover⟩ :=
    sliceLevels t.val hp _ _ hW b m g hgT hgb L
  obtain ⟨U, hu, hshift⟩ := shift_patch hG hp z M E s hcover
  let a := (t.val ^ 2)⁻¹
  have hsmall : ∀ᶠ w in 𝓝 (0 : Y), z + w ∈ U ∧
      (a • g w ∈ W → z + a • g w = z ∨
        (z + a • g w ≠ 0 ∧ complexity F (z + a • g w) < complexity F z)) := by
    have h₁ : Tendsto (fun w => z + w) (𝓝 (0 : Y)) (𝓝 z) := by
      have hc : Continuous (fun w : Y => z + w) := (continuous_const (y := z)).add continuous_id
      simpa only [add_zero] using hc.tendsto 0
    have h₂ : Tendsto (fun w => a • g w) (𝓝 (0 : Y)) (𝓝 0) := by
      have hc : Continuous (fun w => a • g w) :=
        (IsModuleTopology.continuous_of_linearMap g.toLinearMap).const_smul a
      simpa only [map_zero, smul_zero] using hc.tendsto 0
    exact (h₁.eventually (eventually_mem_set.mpr hu)).and
      (h₂.eventually (slice_lower (F := F) hz hn hRank))
  obtain ⟨K, hk, hK, hKc⟩ := LocallyCompactSpace.local_compact_nhds 0 _ hsmall
  have hcW : IsClosed (W : Set Y) := by
    let P := (ad F Y z).range.projection W hW
    have hker : LinearMap.ker P = W := Submodule.ker_projection hW
    rw [← hker]
    exact isClosed_eq (IsModuleTopology.continuous_of_linearMap P) continuous_const
  refine ⟨M, E, E', additive g, (fun w => z + w) '' ((W : Set Y) ∩ K),
    hML, hME, hME', hg, ?_, hEE', (hKc.inter_left hcW).image (continuous_const.add continuous_id),
    (actions hG z M).1 W hW K hk, ?_, ?_⟩
  · intro n x
    rw [shrink_apply, shrink_apply]
    exact (map_smul g _ x).symm
  · intro x hx
    filter_upwards [hshift x hx] with n hns
    rintro _ ⟨w, ⟨_, hw⟩, rfl⟩
    exact hns _ (hK hw).1
  · rintro _ ⟨w, ⟨hwW, hw⟩, rfl⟩
    have he : (shrink t 1).symm (additive g (z + w)) = z + a • g w := by
      apply (shrink t 1).injective
      rw [ContinuousAddEquiv.apply_symm_apply, shrink_apply, pow_one]
      change g (z + w) = _
      rw [map_add, hgz, smul_add, smul_inv_smul₀ (pow_ne_zero 2 t.ne_zero)]
    rw [he]
    exact (hK hw).2 (W.smul_mem a (hgW _ hwW))

end Lie

section Recurrence
open CosetDescent
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  {R : ℕ → Distribution V} {d : ℕ → V ≃ₜ+ V} {r : V → ℕ} {G : Set ((V → V) × ℂ)}

/-- At a fixed pair of levels use covariance on their common refinement. -/
private lemma transport (hcov : LevelCovariance R G) (M N : CosetLevel V) :
    ∀ᶠ i in atTop, ∀ (k : V ≃ₜ+ V) (c : ℂ), (⇑k, c) ∈ G →
      k '' (M.group : Set V) = N.group →
      ∀ x, cosetValues R M x i = c * cosetValues R N (k x) i := by
  filter_upwards [hcov (M.group ⊓ N.group) (M.isOpen.inter N.isOpen)
    (M.isCompact.inter_right (N.group.isClosed_of_isOpen N.isOpen))] with i hi k c hk he x
  exact hi (⇑k, c) hk _ (fun t ht => latticeCosetTest_mem _ N.isOpen N.isCompact (k x) t ht.2)
    _ (fun t ht => latticeCosetTest_mem _ M.isOpen M.isCompact x t ht.1)
    (Howe.coset_transport k M N he x)

/-- At large scales the recurrence preserves any space containing the
preceding values and all sequences supported before one fixed index. -/
private def Step (R : ℕ → Distribution V) (d : ℕ → V ≃ₜ+ V) (M : CosetLevel V)
    (U K : Set V) : Prop :=
  ∃ b : ℕ, ∀ᶠ n in atTop, ∀ x, d (n + 1) x ∈ U → ∀ W : Submodule ℂ (ℕ → ℂ),
    (∀ v : ℕ → ℂ, (∀ i ≥ b, v i = 0) → v ∈ W) →
    (∀ y, d n y ∈ U ∪ K → cosetValues R M y ∈ W) → cosetValues R M x ∈ W

private lemma good_step (M : CosetLevel V) {U K : Set V} (hU : IsCompact U)
    (hK : Good R d M K) (hstep : Step R d M U K) : Good R d M U := by
  obtain ⟨b, hb⟩ := hstep
  obtain ⟨N, hN⟩ := eventually_atTop.1 hb
  obtain ⟨W, hW, hw⟩ := hK
  obtain ⟨T, hT, ht⟩ := bounded_scales R d M hU N
  let pad : (Fin b → ℂ) →ₗ[ℂ] (ℕ → ℂ) := LinearMap.pi fun i =>
    if h : i < b then LinearMap.proj (⟨i,h⟩ : Fin b) else 0
  have hp : pad.range.FG := pad.range.fg_iff_finiteDimensional.mpr inferInstance
  let S := W ⊔ T ⊔ pad.range
  have hWS : W ≤ S := le_sup_left.trans le_sup_left
  have hTS : T ≤ S := le_sup_right.trans le_sup_left
  have hpad (v : ℕ → ℂ) (hv : ∀ i ≥ b, v i = 0) : v ∈ S := by
    apply (le_sup_right : pad.range ≤ S)
    refine ⟨fun j => v j.val, ?_⟩
    funext i
    by_cases hi : i < b
    · simp [pad, hi]
    · simp [pad, hi, hv i (le_of_not_gt hi)]
  refine ⟨S, (hW.sup hT).sup hp, ?_⟩
  intro n
  induction n with
  | zero => exact fun x hx => hTS (ht 0 (Nat.zero_le _) x hx)
  | succ n ih =>
    intro x hx
    by_cases hn : N ≤ n
    · apply hN n hn x hx S hpad
      rintro y (hy | hy)
      · exact ih y hy
      · exact hWS (hw n y hy)
    · exact hTS (ht (n + 1) (Nat.lt_of_not_ge hn) x hx)

private lemma recurrence [LocallyCompactSpace V] {Γ : Set (V ≃ₜ+ V)}
    (hs : ∀ n x, d (n + 1) x = d 1 (d n x))
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (hc : ∀ g ∈ Γ, ∀ n x, d n (g x) = g (d n x))
    (hcov : LevelCovariance R G) (hΓ : ∀ k ∈ Γ, (⇑k, (1 : ℂ)) ∈ G)
    {z : V} (ho : IsOpen {w | w ≠ 0 ∧ r w < r z}) {L : CosetLevel V}
    (h : Patch R Γ d r z L) :
    ∃ (M : CosetLevel V) (U K : Set V), M.group ≤ L.group ∧ U ∈ 𝓝 z ∧ IsCompact U ∧
      IsCompact K ∧ (∀ w ∈ K, w ≠ 0 ∧ r w < r z) ∧ Step R d M U K := by
  classical
  obtain ⟨M, E, E', g, S, hML, hME, hME', ⟨c, hg⟩, hgc, hEE', hS, hreach, hmove, hexit⟩ := h
  obtain ⟨U, hu, hU, hUc⟩ := LocallyCompactSpace.local_compact_nhds z _ hreach
  let f := fun y => (d 1).symm (g y)
  have hf : Continuous f := (d 1).symm.continuous.comp g.continuous
  obtain ⟨K, hK, hKA, ht⟩ := SliceAt.thicken hu (hS.image hf) ho (by
    rintro _ ⟨s, hss, rfl⟩
    exact hexit s hss)
  obtain ⟨B, hB⟩ := eventually_atTop.mp ((transport hcov M M).and (transport hg E E'))
  refine ⟨M, U, K, hML, hu, hUc, hK, fun _ hw => hKA hw, B, ?_⟩
  obtain ⟨Q, hQ, hnQ, a, ha, hsum⟩ := sum_refinement R E M hME
  obtain ⟨J, hJ, _, b, _, hsum'⟩ := sum_refinement R E' M hME'
  have hleft : ∀ᶠ n in atTop, ∀ i : Q, ∀ s ∈ S, ∃ k, LevelSymmetry Γ M k ∧
      ∃ m ∈ M.group, k s = s + d (n + 1) (a i + m) :=
    eventually_all.mpr fun i => hmove (a i) (ha i)
  have hright : ∀ᶠ n in atTop, ∀ j : J, ∀ q ∈ f '' S, q + d n (b j) ∈ U ∪ K :=
    eventually_all.mpr fun j => (hd (b j)).eventually ht
  filter_upwards [hleft, hright] with n hl hr x hx W hpad hw
  obtain ⟨k, hk, hks⟩ := hU hx
  let y := k x
  have hy : d (n + 1) y ∈ S := (hc k hk.1 _ _).symm ▸ hks
  have hright_mem : c • cosetValues R E' (g y) ∈ W := by
    apply W.smul_mem
    rw [hsum']
    apply W.sum_mem
    intro j _
    apply hw
    rw [map_add]
    apply hr
    refine ⟨d (n + 1) y, hy, ?_⟩
    change (d 1).symm (g (d (n + 1) y)) = d n (g y)
    rw [← hgc, hs n (g y), ContinuousAddEquiv.symm_apply_apply]
  apply SliceAt.divide_card (Q := Q)
  refine (W.sub_mem_iff_left hright_mem).mp (hpad _ ?_)
  intro i hi
  have hv (l : V ≃ₜ+ V) (h : LevelSymmetry Γ M l) (v : V) :
      cosetValues R M v i = cosetValues R M (l v) i := by
    simpa only [one_mul] using (hB i hi).1 l 1 (hΓ l h.1) h.2 v
  rw [Pi.sub_apply, sub_eq_zero, Pi.smul_apply, smul_eq_mul,
    ← (hB i hi).2 g c (mem_singleton _) hEE' y, hsum, Finset.sum_apply, Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  obtain ⟨l, hl', m, hm, heq⟩ := hl j _ hy
  have hey : l y = y + a j + m := by
    apply (d (n + 1)).injective
    rw [hc l hl'.1, heq, add_assoc, ← map_add]
  rw [hv k hk x, ← SliceAt.shift R M (y + a j) m hm, ← hey, ← hv l hl' y]

end Recurrence

section Descent
open CosetDescent
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {Y : Type} [LieRing Y] [LieAlgebra F Y] [FiniteDimensional F Y]
  [TopologicalSpace Y] [IsModuleTopology F Y] [IsTopologicalAddGroup Y] [ContinuousSMul F Y]
  [LocallyCompactSpace Y] {t : Fˣ} {R : ℕ → Distribution Y}

omit [FiniteDimensional F Y] in
/-- Away from the cone, conic vanishing for a compact neighborhood
controls all high scales with a single index for the sequence. -/
private lemma off_cone (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (hv : Tempered.ConicVanishing (t ^ 2) (tripleCone Y) R) (hN : IsClosed (tripleCone Y))
    (z : Y) (hz : z ∉ tripleCone Y) (L : CosetLevel Y) :
    ∃ U ∈ 𝓝 z, Good R (shrink t) L U := by
  let p := t ^ 2
  have hp : Tendsto (fun h : ℕ => (p : F) ^ h) atTop (𝓝 0) := by
    simpa only [p, Units.val_pow_eq_pow_val] using Howe.scales_tendsto ht
  obtain ⟨C, hC, hzC, hsub⟩ := exists_compact_subset hN.isOpen_compl hz
  have hd : Disjoint C (tripleCone Y) := Set.disjoint_left.mpr fun _ hx => hsub hx
  obtain ⟨b, hb⟩ := eventually_atTop.mp (hv C hC hd L.group L.isOpen L.isCompact)
  let W := {q : (Y × F) × Y | q.1.1 + q.1.2 • q.2 ∈ interior C}
  have hw : IsOpen W :=
    isOpen_interior.preimage (continuous_fst.fst.add (continuous_fst.snd.smul continuous_snd))
  have hs : ({(z, (0 : F))} : Set (Y × F)) ×ˢ (L.group : Set Y) ⊆ W := by
    rintro ⟨q, y⟩ ⟨hq, -⟩
    change q = _ at hq
    change q.1 + q.2 • y ∈ interior C
    simpa only [hq, zero_smul, add_zero] using hzC
  obtain ⟨U, B, hu, -, hU, hB, h⟩ := generalized_tube_lemma isCompact_singleton L.isCompact hw hs
  obtain ⟨V, hV, D, hD, hVD⟩ :=
    mem_nhds_prod_iff.mp (hu.mem_nhds (hU (Set.mem_singleton _)))
  obtain ⟨P, hP, hPV, hPc⟩ := LocallyCompactSpace.local_compact_nhds z V hV
  refine ⟨P, hP, good_step L hPc (K := ∅) ⟨⊥, Submodule.fg_bot, fun _ _ hx => hx.elim⟩ ?_⟩
  refine ⟨b, ?_⟩
  filter_upwards [(hp.comp (tendsto_add_atTop_nat 1)).eventually hD] with m hm x hx W hpad _
  apply hpad
  intro n hn
  apply hb n hn (m + 1) x
  intro y hy
  rw [smul_add]
  have hx' : p ^ (m + 1) • x ∈ V := hPV hx
  have hm' : (p : F) ^ (m + 1) ∈ D := hm
  have hi : p ^ (m + 1) • x + (p : F) ^ (m + 1) • y ∈ interior C :=
    h (a := ((p ^ (m + 1) • x, (p : F) ^ (m + 1)), y)) ⟨hVD ⟨hx', hm'⟩, hB hy⟩
  rw [← Units.val_pow_eq_pow_val, ← Units.smul_def] at hi
  exact interior_subset hi

variable [CharZero F]

private lemma good_local (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (hi : InnerLevels F R) (hv : Tempered.ConicVanishing (t ^ 2) (tripleCone Y) R)
    (hN : IsClosed (tripleCone Y)) (z : Y) (hz : z ≠ 0) (L : CosetLevel Y) :
    ∃ U ∈ 𝓝 z, Good R (shrink t) L U := by
  obtain ⟨G, hcov, hG, hR⟩ := hi
  have hcomm : ∀ k ∈ small F G, ∀ n x, shrink t n (k x) = k (shrink t n x) := by
    intro k hk n x
    rw [shrink_apply, shrink_apply, hk.2]
  induction z using WellFounded.induction (measure (complexity (Y := Y) F)).wf generalizing L with
  | h z ih =>
    by_cases hn : z ∈ tripleCone Y
    · have hpos : 0 < complexity F z := by simp [complexity, hn]
      obtain ⟨M, U, K, hML, hu, hU, hK, hr, hstep⟩ :=
        recurrence (shrink_succ t) (shrink_zero ht) hcomm hcov (fun k hk => hk.1)
          (open_lower F hN z hpos) (make_slice hG hR ht z hz hpos L)
      apply good_coarser R _ (shrink_zero ht) L M hML hu hU
      apply good_step M hU _ hstep
      exact good_compact R _ M hK fun w hw => ih w (hr w hw).2 (hr w hw).1 M
    · exact off_cone ht hv hN z hn L

end Descent

section Shell
open CosetDescent
variable {V : Type} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
  (D : ℕ → Distribution V) (d : ℕ → V ≃ₜ+ V)

/-- At the first entry into a fixed compact open subgroup, a center starting
outside must be in the compact difference with its image under `d 1`. -/
private lemma all_centers (h0 : ∀ x, d 0 x = x) (hs : ∀ n x, d (n + 1) x = d 1 (d n x))
    (hd : ∀ x, Tendsto (fun n => d n x) atTop (𝓝 0))
    (h : ∀ z : V, z ≠ 0 → ∀ M : CosetLevel V, ∃ P ∈ 𝓝 z, Good D d M P)
    (L : CosetLevel V) :
    ∃ W : Submodule ℂ (ℕ → ℂ), W.FG ∧ ∀ x, cosetValues D L x ∈ W := by
  classical
  let B := (L.group : Set V)
  let C := B \ (d 1 '' B)
  have hC : IsCompact C := L.isCompact.diff ((d 1).toHomeomorph.isOpenMap B L.isOpen)
  have hz : (0 : V) ∉ C := fun hc => hc.2 ⟨0, L.group.zero_mem, map_zero _⟩
  obtain ⟨W, hW, hw⟩ := good_compact D d L hC fun z hzc =>
    h z (fun he => hz (he ▸ hzc)) L
  let T := Submodule.span ℂ (cosetValues D L '' B)
  have hT : T.FG := Submodule.fg_span (finite_values D L L.isCompact)
  refine ⟨W ⊔ T, hW.sup hT, fun x => ?_⟩
  have hex : ∃ n, d n x ∈ B :=
    ((hd x).eventually (L.isOpen.eventually_mem L.group.zero_mem)).exists
  have hm := Nat.find_spec hex
  cases he : Nat.find hex with
  | zero =>
    rw [he, h0] at hm
    exact (le_sup_right : T ≤ W ⊔ T) (Submodule.subset_span ⟨x, hm, rfl⟩)
  | succ n =>
    rw [he] at hm
    refine (le_sup_left : W ≤ W ⊔ T) (hw (n + 1) x ⟨hm, ?_⟩)
    rintro ⟨y, hy, heq⟩
    rw [hs n x] at heq
    have hmin : n < Nat.find hex := by rw [he]; exact Nat.lt_succ_self _
    exact Nat.find_min hex hmin ((d 1).injective heq ▸ hy)

end Shell

/-- In fact the entire sequence has finite rank on every open period subgroup. -/
theorem finite {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {Y : Type} [LieRing Y] [LieAlgebra F Y]
    [FiniteDimensional F Y] [TopologicalSpace Y] [IsModuleTopology F Y]
    [IsTopologicalAddGroup Y] [HasCentralRadical F Y] {t : Fˣ}
    (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) {R : ℕ → Distribution Y}
    (hi : InnerLevels F R) (hv : Tempered.ConicVanishing (t ^ 2) (tripleCone Y) R)
    (B : CosetLevel Y) : HoweFinite R := by
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : T2Space Y := t2Space_of_finiteDimensional F Y
  have := IsModuleTopology.toContinuousSMul F Y
  have := locallyCompactSpace_of_finiteDimensional F Y
  exact CosetDescent.howe R B (all_centers R (shrink t)
    (fun x => by rw [shrink_apply, pow_zero, one_smul]) (shrink_succ t) (shrink_zero ht)
    (good_local ht hi hv (isClosed_tripleCone F Y)))

end ConicHowe

/-- Conic vanishing and eventual inner covariance imply both local Howe bounds. -/
theorem conicHowe : ConicHoweStatement := by
  intro F _ _ _ _ _ Y _ _ _ _ _ _ hY t ht R hi hv
  have := locallyCompactSpace_of_finiteDimensional F Y
  have := secondCountableTopology_of_finiteDimensional F Y
  have := compactOpenExhaustion_of_finiteDimensional F Y
  obtain ⟨L, hLc, hLo, _⟩ := CompactOpenExhaustion.exists_superset {(0 : Y)} isCompact_singleton
  have hfin := ConicHowe.finite ht hi hv ⟨L, hLo, hLc⟩ L hLo
  exact ⟨Tempered.ShellDescent.concentrates hv, L, hLo, hLc, _, hfin,
    Eventually.of_forall fun n => Submodule.subset_span ⟨n, rfl⟩⟩

end Langlands.Endoscopy.LieTrace

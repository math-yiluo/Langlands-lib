import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitSigns
import Langlands.Covering.KazhdanPatterson.KPRankTwoSlopeWeyl
import Langlands.Covering.KazhdanPatterson.KPRankTwoConjugateLimit

noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson.Nonsplit
open Filter LocalClassField GeneralLinear KTheory
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open scoped _root_.Topology commutatorElement
attribute [local instance] trivialCoefficientAction
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {n : ℕ} [NeZero n]
local notation "P" => F × Fˣ
local notation "GL" => GeneralLinear 2 F
local notation "A" => rootsOfUnity n F
local notation "Mat" => Matrix (Fin 2) (Fin 2) F
open BaseChange
open NormalizedTwoCocycle.Extension (projection_sectionMap)

def powerParam (n : ℕ) (q : F × F) := kpRankTwoParameters (companion q ^ n)

def scaled (n : ℕ) (q : F × F) (z : P) := rep (unscale n q z)

section
omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [NeZero n]

omit [CharZero F] in
theorem param_det (x : GL) : (kpRankTwoParameters x).1^2 - (kpRankTwoParameters x).2 ≠ 0 := by
  simpa [kpRankTwoParameters] using x.det_ne_zero

theorem pow_param (n : ℕ) {q : F × F} (h : ¬ IsSquare q.2) :
    (powerParam n q).2 = kpRankTwoSlope n q ^ 2 * q.2 := by
  unfold powerParam kpRankTwoParameters
  rw [RankTwoPower.pow_eq _ _ (param_companion (nonsq_det h)), val_companion (nonsq_det h)]
  simp [Matrix.trace_fin_two, Matrix.det_fin_two]
  ring

theorem scaled_coord (n : ℕ) {q : F × F} (h : ¬ IsSquare q.2) (hb : kpRankTwoSlope n q ≠ 0)
    (z : P) : coord ((scaled n q z)⁻¹ * companion q ^ n * scaled n q z) = z := by
  let g := scaled n q z
  have he : g⁻¹ * companion q ^ n * g = (g⁻¹ * companion q * g) ^ n := by
    simpa using (map_pow (MulAut.conj g⁻¹) (companion q) n)
  unfold coord
  rw [param_conj,he,RankTwoPower.pow_eq _ _ ((param_conj _ _).trans
    (param_companion (nonsq_det h)))]
  unfold g scaled
  rw [val_orbit (nonsq_det h) (unscale n q z)]
  have hf : (kpRankTwoParameters (companion q ^ n)).1 =
      ((!![q.1,1;q.2,q.1] : Mat)^n) 0 0 := by
    unfold kpRankTwoParameters
    rw [RankTwoPower.pow_eq _ _ (param_companion (nonsq_det h)), val_companion (nonsq_det h)]
    simp [Matrix.trace_fin_two]
    ring
  rw [hf]
  have hv : kpRankTwoSlope n q * (↑(unscale n q z).2 : F) = z.2 := by
    simp only [unscale,dil,Units.val_mul,Units.val_inv_eq_inv_val,unit_val hb]
    field_simp
  apply Prod.ext
  · simp [mat,hv]
    simp [unscale,dil,Units.val_inv_eq_inv_val,unit_val hb]
    field_simp
  · apply Units.ext
    simp [mat,hv,unit_val z.2.ne_zero]

theorem scaled_eq (n : ℕ) {q : F × F} (h : ¬ IsSquare q.2) (hb : kpRankTwoSlope n q ≠ 0)
    (z : P) : (scaled n q z)⁻¹ * companion q ^ n * scaled n q z =
      (rep z)⁻¹ * companion (powerParam n q) * rep z := by
  have hh : ¬ IsSquare (powerParam n q).2 := by
    rw [pow_param n h]
    rintro ⟨a,ha⟩
    apply h
    refine ⟨a / kpRankTwoSlope n q, ?_⟩
    field_simp
    linear_combination ha
  have hp := param_conj (companion q ^ n) (scaled n q z)
  have ho := orbit_coord _ hp (param_det _) (upper_ne _ hp hh)
  rw [scaled_coord n h hb] at ho
  exact ho.symm
end

omit [CharZero F] in
theorem continuous_powerParam (n : ℕ) {q : F × F} (h : ¬ IsSquare q.2) :
    ContinuousAt (powerParam n) q :=
  continuous_param.continuousAt.comp ((continuous_companion (nonsq_det h)).pow n)

def Good (n : ℕ) (q : F × F) : Prop := ¬ IsSquare q.2 ∧ kpRankTwoSlope n q ≠ 0 ∧
  JacquetLanglands.IsRegularSemisimple (companion q ^ n)

abbrev near (n : ℕ) (p : F × F) := 𝓝[{q | Good n q}] p


def liftScaled (n : ℕ) (σ : CentralTwoCocycle GL A) (q : F × F) (z : P) :=
  sectionMap σ (scaled n q z)

omit [NeZero n] in
set_option maxHeartbeats 800000 in
theorem tendsto_ratio (hn : (n : F) ≠ 0) (he : Even n)
    (σ : CentralTwoCocycle GL A) (D : LocalSplitData (projection σ)) {p : F × F} (hd : ¬ IsSquare p.2)
    (ha : p.1 = 0) (z : P) :
    letI := D.topology
    let Z := kpNthPowerLift σ n (companion p)
    ∃ y, Tendsto (fun i : (F × F) × P => (liftScaled n σ i.1 i.2)⁻¹ *
      (Z⁻¹ * kpNthPowerLift σ n (companion i.1)) * liftScaled n σ i.1 i.2)
      (near n p ×ˢ 𝓝 z) (𝓝 y) := by
  let := D.topology
  have := D.isTopologicalGroup
  let l := near n p ×ˢ 𝓝 z
  have hq : Tendsto Prod.fst l (𝓝 p) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hz : Tendsto Prod.snd l (𝓝 z) := tendsto_snd
  let Z := kpNthPowerLift σ n (companion p)
  let x (i : (F × F) × P) := Z⁻¹ * kpNthPowerLift σ n (companion i.1)
  let g (i : (F × F) × P) := (liftScaled n σ i.1 i.2)⁻¹
  have hA : ∀ a : A, a ^ n = 1 := fun a => Subtype.ext a.property
  have hx : Tendsto x l (𝓝 1) := by
    have h : Tendsto (fun i => kpNthPowerLift σ n (companion i.1)) l (𝓝 Z) :=
      ((continuous_kpNthPowerLift σ D hA).tendsto _).comp
        ((continuous_companion (nonsq_det hd)).tendsto.comp hq)
    simpa only [inv_mul_cancel] using h.const_mul Z⁻¹
  have hr := (continuous_rep.tendsto z).comp hz
  have hc := (continuous_companion (param_det (companion p ^ n))).tendsto.comp
    ((continuous_powerParam n hd).tendsto.comp hq)
  have hu : Tendsto (fun i => projection σ (g i * x i * (g i)⁻¹)) l
      (𝓝 ((companion p ^ n)⁻¹ * ((rep z)⁻¹ * companion (powerParam n p) * rep z))) := by
    refine ((hr.inv.mul hc |>.mul hr).const_mul _).congr' ?_
    have hg : ∀ᶠ i in l, Good n i.1 := tendsto_fst.eventually self_mem_nhdsWithin
    filter_upwards [hg] with i hi
    simp only [Function.comp_apply,g,x,Z,liftScaled,map_mul,map_inv,inv_inv,
      projection_sectionMap,projection_kpNthPowerLift,← scaled_eq n hi.1 hi.2.1]
    have hm : (companion p ^ n)⁻¹ ∈ Subgroup.center GL := by
      rw [center_pow he ha hd]
      exact Subgroup.inv_mem _ (scalarToCenter _).property
    rw [← mul_assoc,← mul_assoc,← mul_assoc,
      Subgroup.mem_center_iff.mp hm]
  simpa only [g,x,inv_inv] using kpRankTwoConjugateLimit F n hn A hA σ D _ l x g hx _ hu


def starOrbit (K : CentralTwoCocycle GL A) (H : Fˣ →* Fˣ →* A)
    (hn : (n : F) ≠ 0) (q : F × F) (z : P) : (K.pointwiseMul (determinantTwist H 0)).Extension :=
  (liftScaled n (K.pointwiseMul (determinantTwist H 0)) q z)⁻¹ *
    kpTwistedStarMap hn K H 0 (companion q) * liftScaled n (K.pointwiseMul (determinantTwist H 0)) q z

set_option maxHeartbeats 800000 in
theorem tendsto_starOrbit (K : CentralTwoCocycle GL A) (H : Fˣ →* Fˣ →* A)
    (hn : (n : F) ≠ 0) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (ht : ∀ t u : Fin 2 → Fˣ, (K.pointwiseMul (determinantTwist H 0))
      (Iwasawa.diagonalUnits t,Iwasawa.diagonalUnits u) = torusPairing H 0 t u)
    (D : LocalSplitData (projection (K.pointwiseMul (determinantTwist H 0)))) {p : F × F} (hd : ¬ IsSquare p.2)
    (hs : kpRankTwoSlope n p = 0) (z : P) :
    letI := D.topology
    ∃ y, Tendsto (fun i : (F × F) × P => starOrbit K H hn i.1 i.2) (near n p ×ˢ 𝓝 z) (𝓝 y) := by
  let G := K.pointwiseMul (determinantTwist H 0)
  let := D.topology
  have := D.isTopologicalGroup
  obtain ⟨ha,c,hc⟩ := kpRankTwoSlopeSign F n he hζ p hd hs
  obtain ⟨y,hy⟩ := tendsto_ratio hn he G D hd ha z
  let Z := kpNthPowerLift G n (companion p)
  let d := unit p.2
  let b := c * hilbertSymbol F d (z.2⁻¹)
  refine ⟨_, (hy.const_mul (inl G (kpSignRootOfUnity he b) * Z)).congr' ?_⟩
  let l := near n p ×ˢ 𝓝 z
  have hq : Tendsto Prod.fst l (𝓝 p) := tendsto_fst.mono_right nhdsWithin_le_nhds
  have hg : ∀ᶠ i in l, Good n i.1 := tendsto_fst.eventually self_mem_nhdsWithin
  have hz : Tendsto (fun i : (F × F) × P => (↑((i.2.2 : Fˣ)⁻¹) : F)) l (𝓝 (↑(z.2⁻¹) : F)) := by
    have hv : Continuous (fun w : P => (↑(w.2⁻¹) : F)) := by fun_prop
    exact (hv.tendsto z).comp tendsto_snd
  filter_upwards [hg,hq.eventually hc,kpQuadraticEntrySign_eventually d.ne_zero (z.2⁻¹).ne_zero
    tendsto_const_nhds hz] with i hi hci hzi
  rw [symbol_unit,symbol_unit] at hzi
  let g := liftScaled n G i.1 i.2
  let u := kpStarSign (companion i.1)
  let v := hilbertSymbol F d (determinant (projection G g))
  have huv : u * v = b := (cancel he hd hi.1 hi.2.2 hi.2.1 (hci hi.2.1) i.2).trans
    (congrArg (c * ·) hzi)
  have hZ : projection G Z = scalar (d ^ (n/2)) :=
    (projection_kpNthPowerLift _ _ _).trans (center_pow he ha hd)
  have hgZ := scalar_action hn he hζ H hH G ht d Z g hZ
  let a := inl G (kpSignRootOfUnity he u)
  have hga : g⁻¹ * a = a * g⁻¹ := Subgroup.mem_center_iff.mp ((G).inl_mem_center _) _
  have heq : inl G (kpSignRootOfUnity he b) * Z = a * (g⁻¹ * Z * g) := by
    rw [hgZ,← huv,map_mul,map_mul,mul_assoc]
  let Y := kpNthPowerLift G n (companion i.1)
  have hstar : kpTwistedStarMap hn K H 0 (companion i.1) = a * Y := by
    simp only [kpTwistedStarMap,kpDeterminantStarCorrection,zero_mul,neg_zero,zpow_zero,
      map_one,one_mul,kpStarMap,dite_eq_left he]
    rfl
  rw [starOrbit,hstar,heq]
  change a * (g⁻¹ * Z * g) * (g⁻¹ * (Z⁻¹ * Y) * g) = g⁻¹ * (a * Y) * g
  rw [← mul_assoc g⁻¹ a,hga]
  group

end Langlands.KazhdanPatterson.Nonsplit

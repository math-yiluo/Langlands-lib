import Langlands.Covering.KazhdanPatterson.KPRankTwoNonsplitMeasure
import Langlands.Covering.KazhdanPatterson.KPRankTwoSlopeSign
import Langlands.Covering.KazhdanPatterson.KPRankTwoTraceSymbol
import Langlands.Covering.KazhdanPatterson.KPQuadraticHilbertPairing
import Langlands.Covering.KazhdanPatterson.DeterminantPowerSpecialPair
import Langlands.Covering.KazhdanPatterson.KPSemisimpleLiftGeometry
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof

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

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem det_rep (z : P) : determinant (rep z) = z.2⁻¹ := by
  apply Units.ext
  change (rep z).val.det = _
  simp [val_rep,Matrix.det_fin_two]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] in
theorem nonsq_ne {d : F} (h : ¬ IsSquare d) : d ≠ 0 := fun he => h ⟨0, by simp [he]⟩

theorem symbol_unit (d v : Fˣ) : kpQuadraticEntrySign (d : F) (v : F) = hilbertSymbol F d v := by
  rw [kpQuadraticEntrySign, dite_eq_left ⟨d.ne_zero,v.ne_zero⟩]
  rw [show Units.mk0 _ d.ne_zero = d from Units.ext rfl,show Units.mk0 _ v.ne_zero = v from Units.ext rfl]

theorem nearby_nonsq {p : F × F} (hd : ¬ IsSquare p.2) : ∀ᶠ q in 𝓝 p, ¬ IsSquare q.2 := by
  have h := nonsq_ne hd
  obtain ⟨v,hv⟩ := exists_hilbertSymbol_eq_neg_one (a := Units.mk0 _ h) hd
  filter_upwards [kpQuadraticEntrySign_eventually h v.ne_zero (continuous_snd.tendsto p)
    tendsto_const_nhds, continuous_snd.continuousAt.eventually_ne h] with q hq h0
  rintro ⟨a,ha⟩
  have ha0 : a ≠ 0 := fun hz => h0 (by rw [ha,hz,zero_mul])
  have hh : Units.mk0 _ h0 = Units.mk0 a ha0 ^ 2 := Units.ext (by simpa [sq] using ha)
  rw [kpQuadraticEntrySign, dite_eq_left ⟨h0,v.ne_zero⟩,hh,hilbertSymbol_sq_left,
    kpQuadraticEntrySign,dite_eq_left ⟨h,v.ne_zero⟩] at hq
  rw [show Units.mk0 _ v.ne_zero = v from Units.ext rfl] at hq
  rw [hv] at hq
  exact (by decide : (1 : ℤˣ) ≠ -1) hq

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F] [NeZero n] in
theorem center_pow (he : Even n) {p : F × F} (ha : p.1 = 0) (hd : ¬ IsSquare p.2) :
    companion p ^ n = scalar (unit p.2 ^ (n/2)) := by
  have hs : (companion p).val ^ 2 = p.2 • (1 : Mat) := by
    rw [val_companion (nonsq_det hd),ha]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sq,Matrix.mul_apply,Fin.sum_univ_two]
  apply Units.ext
  rw [Units.val_pow_eq_pow_val, show n = 2 * (n/2) from (Nat.mul_div_cancel' he.two_dvd).symm,
    pow_mul,hs,_root_.smul_pow,one_pow,Nat.mul_div_cancel_left _ (by decide : 0 < 2)]
  change _ = Matrix.scalar _ (↑(unit p.2 ^ (n/2)) : F)
  rw [Units.val_pow_eq_pow_val,unit_val (nonsq_ne hd)]
  ext i j
  simp [Matrix.scalar_apply, Matrix.one_apply, Matrix.diagonal_apply]

variable (he : Even n)

set_option maxHeartbeats 1000000 in
theorem scalar_action
    (hn : (n : F) ≠ 0) (he : Even n) (hζ : (primitiveRoots n F).Nonempty)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (hH : H = (hilbertNormResiduePairing hζ)⁻¹)
    (σ : CentralTwoCocycle (GeneralLinear 2 F) (rootsOfUnity n F))
    (ht : ∀ t u : Fin 2 → Fˣ,
    σ (GeneralLinear.Iwasawa.diagonalUnits t,GeneralLinear.Iwasawa.diagonalUnits u) = torusPairing H 0 t u)
    (d : Fˣ) (Z g : σ.Extension) (hz : projection σ Z = scalar (d ^ (n/2))) :
    g⁻¹ * Z * g = inl σ (kpSignRootOfUnity he (hilbertSymbol F d (determinant (projection σ g)))) * Z := by
  have h := commutator_scalar_lift H 0 σ ht (hilbertNormResiduePairing_skew hζ (.inr hH))
    n hn (fun a => Subtype.ext a.property) _ Z g hz
  rw [show (↑(2 : ℕ) * (2 * 0 + 1) - 1 : ℤ) = 1 by decide, zpow_one, map_pow,
    MonoidHom.pow_apply,kpHilbertPairing_pow_half he hζ H (.inr hH)] at h
  let a : A := kpSignRootOfUnity he (hilbertSymbol F d (determinant (projection σ g)))
  have hc : g⁻¹ * inl σ a = inl σ a * g⁻¹ := Subgroup.mem_center_iff.mp (σ.inl_mem_center a) _
  change ⁅Z,g⁆ = inl σ a at h
  change _ = inl σ a * Z
  calc
    _ = g⁻¹ * ⁅Z,g⁆ * g * Z := by rw [commutatorElement_def]; group
    _ = _ := by rw [h,hc]; group


def unscale (n : ℕ) (q : F × F) (z : P) : P := dil (unit (kpRankTwoSlope n q))⁻¹ z

include he in
theorem cancel {p q : F × F} (hd : ¬ IsSquare p.2) (h : ¬ IsSquare q.2)
    (hr : JacquetLanglands.IsRegularSemisimple (companion q ^ n)) (hb : kpRankTwoSlope n q ≠ 0)
    {c : ℤˣ} (hc : kpQuadraticEntrySign (-(q.1^2-q.2)) (2*q.1) *
      kpQuadraticEntrySign p.2 (kpRankTwoSlope n q) = c) (z : P) :
    kpStarSign (companion q) * hilbertSymbol F (unit p.2) (determinant (rep (unscale n q z))) =
      c * hilbertSymbol F (unit p.2) (z.2⁻¹) := by
  have ht : (companion q).val.trace = 2*q.1 := by
    simp [val_companion (nonsq_det h),Matrix.trace_fin_two,two_mul]
  have hdet : (companion q).val.det = q.1^2-q.2 := by
    simp [val_companion (nonsq_det h),Matrix.det_fin_two,sq]
  have heq : kpQuadraticEntrySign p.2 (kpRankTwoSlope n q) =
      hilbertSymbol F (unit p.2) (unit (kpRankTwoSlope n q)) := by
    rw [← symbol_unit,unit_val (nonsq_ne hd),unit_val hb]
  rw [kpRankTwoTraceSign (NeZero.ne n) he _ hr,ht,hdet,det_rep,← hc,heq]
  simp only [unscale,dil,mul_inv_rev,inv_inv,map_mul,mul_assoc]

end Langlands.KazhdanPatterson.Nonsplit

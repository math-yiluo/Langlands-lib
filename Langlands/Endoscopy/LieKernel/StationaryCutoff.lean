import Langlands.Endoscopy.LieKernel.StationaryNoncritical
import Langlands.HarmonicAnalysis.Bicharacter.CompactOpenDuality

/-! # Radial cutoffs for the common orbital integral -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel.Stationary

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology MeasureTheory MulAction QuotientIntegration
open HarmonicAnalysis HarmonicAnalysis.UnitConjugation Filter _root_.Topology Set Metric
open GroupScheme.Lie CharZeroLocalField Norms ActionOrbital
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances ENNReal

universe u

set_option maxRecDepth 5000
set_option maxHeartbeats 1400000
set_option synthInstance.maxHeartbeats 120000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
  {ψ : UnitaryAdditiveCharacter F} {P : Kernel G ψ} {x y : Space G}

omit [CharZero F] in
private theorem radial (P : Kernel G ψ) {U : Set (Space G)} (hU : U ∈ 𝓝 0)
    {K : ℝ} (hK : 0 < K) :
    ∃ L : AddSubgroup (Space G), IsOpen (L : Set (Space G)) ∧ IsCompact (L : Set (Space G)) ∧
      (L : Set (Space G)) ⊆ U ∧ ∃ R : ℝ, K < R ∧ cutoff P L = {v | ‖v‖ ≤ R} := by
  have := compactOpenExhaustion_of_finiteDimensional F (Space G)
  have := dx_haar P
  have he := isSelfDualBicharacter_pairingCharacter ψ P.pairing.symmetric P.pairing.nonsingular
  let D := ContinuousLinearMap.id F (Space G)
  have hb : ∀ w, ‖w‖ ≤ (1 : ℝ) * ‖D w‖ := fun _ => by rw [one_mul]; exact le_rfl
  obtain ⟨r, hr, hsub⟩ := Metric.mem_nhds_iff.mp hU
  let J := band D (half_pos hr)
  have hJ : (J : Set (Space G)) ⊆ U := by
    intro w hw
    apply hsub
    rw [mem_ball, dist_zero_right]
    exact lt_of_le_of_lt (show ‖w‖ ≤ r / 2 from hw) (half_lt_self hr)
  have ho := band_open D (half_pos hr)
  have hc := band_compact (half_pos hr) zero_lt_one hb
  have hA := he.isCompact_annihilator_compactOpen J ho hc
  obtain ⟨R, hR, hRA⟩ := hA.isBounded.subset_closedBall_lt K 0
  let H := band D (hK.trans hR)
  have hHo := band_open D (hK.trans hR)
  have hHc := band_compact (hK.trans hR) zero_lt_one hb
  let L := he.annihilator (H : Set (Space G))
  refine ⟨L, he.isOpen_annihilator hHc, he.isCompact_annihilator_compactOpen H hHo hHc,
    ?_, R, hR, ?_⟩
  · intro v hv
    apply hJ
    rw [← compactOpenDoubleAnnihilator he J P.dx ho hc]
    intro w hw
    apply hv w
    have hh := hRA hw
    rw [mem_closedBall, dist_zero_right] at hh
    exact hh
  · exact congrArg (fun B : AddSubgroup (Space G) => (B : Set (Space G)))
      (compactOpenDoubleAnnihilator he H P.dx hHo hHc)

omit [CharZero F] in
private theorem radial_wave (P : Kernel G ψ) {L : AddSubgroup (Space G)} {R : ℝ}
    (hL : cutoff P L = {v | ‖v‖ ≤ R}) (x y : Space G) (a : F) :
    orbitFunction (rationalPoints G) x (wave P L (a • y)) =
      fun t => (if ‖point x t‖ ≤ R then (1 : ℂ) else 0) * phaseValue P y a (point x t) := by
  funext t
  induction t using Quotient.inductionOn with
  | h g =>
    change wave P L (a • y) (g⁻¹ • x) = (if ‖g⁻¹ • x‖ ≤ R then (1 : ℂ) else 0) *
      ψ.complex (a * P.pairing.form (g⁻¹ • x) y)
    unfold wave
    rw [hL]
    by_cases hv : ‖g⁻¹ • x‖ ≤ R
    · rw [ite_eq_left hv, one_mul, indicator_of_mem (show g⁻¹ • x ∈ {v | ‖v‖ ≤ R} from hv),
        map_smul (P.pairing.form (g⁻¹ • x)) a, smul_eq_mul]
    · rw [ite_eq_right hv, zero_mul, indicator_of_notMem (show g⁻¹ • x ∉ {v | ‖v‖ ≤ R} from hv)]

/-- Both dilations reduce to the same finite sum, before normalization. -/
theorem reduce_to_sum (hP : P.IsKernel) (N : P.Normalization) (hx : Regular G x) (hy : Regular G y)
    {S : Finset (Space G)} {q : Space G → LinearMap.BilinForm F (Space G ⧸ Cartan G y)}
    (hS : ∀ z, z ∈ S ↔ z ∈ Cartan G y ∧ ∃ g : rationalPoints G, g • x = z)
    (hq : ∀ z ∈ S, (q z).IsSymm ∧ (q z).Nondegenerate ∧ ∀ h k,
      q z ((Cartan G y).mkQ h) ((Cartan G y).mkQ k) = P.pairing.form ⁅h, z⁆ ⁅y, k⁆) :
    ∃ R : ℝ, 0 < R ∧ ∀ a : F, R < ‖a‖ →
      let I := ∑ z ∈ S, contribution P N y z (q z) a
      P.iHat (a • x) y = (↑(N.b y / N.a *
        (lieDiscriminantFactor F (a • x) * lieDiscriminantFactor F y)) : ℂ) * I ∧
      P.iHat x (a • y) = (↑(N.b y / N.a *
        (lieDiscriminantFactor F x * lieDiscriminantFactor F (a • y))) : ℂ) * I := by
  obtain ⟨K, hK, R, hR, hi⟩ := orbital_sum hP N hx hy hS hq
  refine ⟨R, hR, fun a ha => ?_⟩
  have ha' := norm_pos_iff.mp (hR.trans ha)
  obtain ⟨U, hU, h⟩ := common_integral P hP N ha' hx hy
  obtain ⟨L, ho, hc, hLU, r, hr, hL⟩ := radial P hU hK
  have hint := integrable_wave P L ho hc hP hx (a • y)
  have he := radial_wave P hL x y a
  rw [he] at hint
  have heval := hi a ha (fun v => if ‖v‖ ≤ r then (1 : ℂ) else 0)
    (fun u v huv => by rw [huv]) (fun v hv => ite_eq_left (hv.trans hr.le)) hint
  have heq := h L ho hc hLU
  unfold orbitalIntegral at heq
  rw [he, heval] at heq
  exact heq

end Langlands.Endoscopy.LieKernel.Stationary

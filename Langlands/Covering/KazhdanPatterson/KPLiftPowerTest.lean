import Langlands.Covering.KazhdanPatterson.KPCharacterLocalIntegrabilityProof
import Langlands.Covering.KazhdanPatterson.KPCharacterLiftTransport
import Langlands.Covering.KazhdanPatterson.KPStarCharacterTransform
import Langlands.Covering.KazhdanPatterson.KPEllipticTorusCharacter
import Langlands.Covering.KazhdanPatterson.KPStarCharacterDeterminationReductionProof
import Langlands.Covering.KazhdanPatterson.KPNormalizedWeylIntertwiningProof
import Langlands.Covering.KazhdanPatterson.CenterExponent
import Langlands.Covering.KazhdanPatterson.KPCuspidalGlobalCorrespondenceStatement

/-! # Distribution characters of lifts on tests supported over powers -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis KTheory GeneralLinear GeneralLinear.Iwasawa
open NormalizedTwoCocycle.Extension (projection inl)
open JacquetLanglands (IsRegularSemisimple HasCharacterValue)

attribute [local instance] trivialCoefficientAction

/-- The good regular elements over which a test would need information beyond
the character lifting identity. -/
def kpGoodRegularNonpowers {F : Type} [Field F] {r n : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) : Set G.Extension :=
  {g | IsRegularSemisimple (projection G g) ∧ IsGoodCoverElement (projection G) g ∧
    ¬ ∃ x : GeneralLinear r F, projection G g = x ^ n}

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {n r : ℕ} [NeZero n]
  (hζ : (primitiveRoots n F).Nonempty) {hn : (n : F) ≠ 0}
  {hA : ∀ a : rootsOfUnity n F, a ^ n = 1} {H : Fˣ →* Fˣ →* rootsOfUnity n F}
  (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
  (hr : 0 < r) {c : ℤ}
  {hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F)}
  {ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F}
  (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y)

local notation "K" => steinbergKPCocycle hc ψ n hn hA H 0
local notation "G" => CentralTwoCocycle.pointwiseMul K (determinantTwist H c)

include hH hr hψ

/-- Under good regular support, coprimality at the full rank absorbs the
central factor into a power. -/
theorem kpGoodRegularNonpowers_eq_empty (support : KPGoodRegularSupportStatement)
    (hr' : 1 < r) (h1 : KPMezoAssumptionOne n r c) : kpGoodRegularNonpowers G = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  rintro g ⟨hg, hgood, hnp⟩
  obtain ⟨z, x, hz, _⟩ := support F n hζ hn hA H hH r hr c hc ψ hψ g hg hgood
  have hd : ∀ t u : Fin r → Fˣ, (G) (diagonalUnits t, diagonalUnits u) = torusPairing H c t u := by
    intro t u
    have hskew (a b : Fˣ) : H⁻¹ a b * H⁻¹ b a = 1 := by
      simp only [MonoidHom.inv_apply, hilbertNormResiduePairing_skew hζ hH a b, inv_inv, inv_mul_cancel]
    rw [CentralTwoCocycle.pointwiseMul_apply, steinbergKPCocycle_diagonal hc ψ n hn hA H 0
      (fun _ => hψ _) hskew, determinantTwist_apply, determinant_diagonalUnits,
      determinant_diagonalUnits, torusPairing_apply, zpow_zero, mul_one, torusPairing_apply]
    rfl
  obtain ⟨ζ, hmem⟩ := hζ
  have hp := (mem_primitiveRoots (NeZero.pos n)).mp hmem
  have hu : IsPrimitiveRoot (Units.mk0 ζ (hp.ne_zero (NeZero.ne n))) n :=
    IsPrimitiveRoot.coe_units_iff.mp hp
  obtain ⟨a, ha⟩ := (cover_mem_center_iff_scalarCenterExponent G H c hd hr
    (hilbertNormResiduePairing_skew _ hH) n (NeZero.pos n) hn hA
    (hilbertNormResiduePairing_radical _ hH) hu z.val).mp z.property
  have hdeg : scalarCenterExponent n r c = n := by
    rw [scalarCenterExponent, show (r : ℤ) - 1 + 2 * r * c = (r : ℤ) * (1 + 2*c) - 1 by ring,
      (h1 r hr' le_rfl).2, Nat.div_one]
  rw [hdeg] at ha
  have hcomm : Commute (scalar a) x := Matrix.GeneralLinearGroup.scalar_commute a x
  apply hnp
  exact ⟨scalar a * x, hz.trans (by rw [hcomm.mul_pow, ← map_pow]; exact congrArg (· * x ^ n) ha)⟩

set_option maxHeartbeats 2600000 in
/-- Lifts with a common linear target have the same distribution on every test
vanishing on good regular nonpowers. -/
theorem IsKPCharacterLift.distribution_eq_on_power_test :
    let κ := K
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_t2Space F r
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace σ.Extension := borel _
    haveI : BorelSpace σ.Extension := ⟨rfl⟩
    ∀ {V V' W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      [AddCommGroup W] [Module ℂ W]
      {τ : Representation ℂ σ.Extension V} {τ' : Representation ℂ σ.Extension V'}
      {π : Representation ℂ (GeneralLinear r F) W},
      IsKPCharacterLift hn κ H c D ε τ π → IsKPCharacterLift hn κ H c D ε τ' π →
      ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ht : IsAdmissible τ) (ht' : IsAdmissible τ')
        (f : SchwartzBruhat σ.Extension), (∀ g ∈ kpGoodRegularNonpowers σ, f g = 0) →
        Character.distribution μ τ ht f = Character.distribution μ τ' ht' f := by
  intro κ σ D ε
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have : T2Space σ.Extension := D.t2Space
  have : LocallyCompactSpace σ.Extension := D.locallyCompactSpace
  have : TotallyDisconnectedSpace σ.Extension := D.totallyDisconnectedSpace
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro V V' W _ _ _ _ _ _ τ τ' π h h' μ _ ht ht' f hf
  have hc' := kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ D
  obtain ⟨Θ, hΘ, val, _⟩ := hc' V τ ht h.1
  obtain ⟨Θ', hΘ', val', _⟩ := hc' V' τ' ht' h'.1
  rw [(hΘ μ).2 f, (hΘ' μ).2 f]
  apply integral_congr_ae
  filter_upwards [ae_regularSemisimple_projection σ D hn μ] with g hg
  by_cases hnz : f g = 0
  · simp [hnz]
  apply congrArg (f g * ·)
  by_cases hgood : IsGoodCoverElement (projection σ) g
  · obtain ⟨x, hx⟩ := of_not_not fun hno => hnz (hf g ⟨hg, hgood, hno⟩)
    have hxreg : IsRegularSemisimple (x ^ n) := hx ▸ hg
    obtain ⟨_, hπ, hrel⟩ := h.2.2.2
    obtain ⟨_, b, _, hb, _⟩ := hrel x hxreg
    have hk : g * (kpTwistedStarMap hn κ H c x)⁻¹ ∈ (projection σ).ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, projection_kpTwistedStarMap, hx, mul_inv_cancel]
    rw [← NormalizedTwoCocycle.Extension.range_inl_eq_ker_projection] at hk
    obtain ⟨a, ha⟩ := hk
    have hs : inl σ a * kpTwistedStarMap hn κ H c x = g := by rw [ha, inv_mul_cancel_right]
    have hv := BaseChange.hasCharacterValue_mul_left_of_scalar
      (h.hasCharacterValue_star ht hπ x hxreg b hb) (h.2.1 a)
    have hv' := BaseChange.hasCharacterValue_mul_left_of_scalar
      (h'.hasCharacterValue_star ht' hπ x hxreg b hb) (h'.2.1 a)
    rw [hs] at hv hv'
    exact ((val g hg).unique hv).trans (hv'.unique (val' g hg))
  · exact (hasCharacterValue_eq_zero_of_not_good ε h.2.1 (val g hg) hgood).trans
      (hasCharacterValue_eq_zero_of_not_good ε h'.2.1 (val' g hg) hgood).symm

set_option maxHeartbeats 1300000 in
/-- Under good regular support and Mezo's first assumption, equivalent linear
targets yield equivalent genuine sources, with no central character specified. -/
theorem IsKPCharacterLift.nonempty_equiv_of_mezo_one
    (support : KPGoodRegularSupportStatement) (hr' : 1 < r) (h1 : KPMezoAssumptionOne n r c) :
    ∀ (D : LocalSplitData (projection G)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      {V V' W W' : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup V'] [Module ℂ V']
      [AddCommGroup W] [Module ℂ W] [AddCommGroup W'] [Module ℂ W']
      {τ : Representation ℂ (G).Extension V} {τ' : Representation ℂ (G).Extension V'}
      {π : Representation ℂ (GeneralLinear r F) W} {π' : Representation ℂ (GeneralLinear r F) W'},
      IsKPCharacterLift hn K H c D ε τ π → IsKPCharacterLift hn K H c D ε τ' π' →
        π.Equiv π' → Nonempty (τ.Equiv τ') := by
  intro D ε V V' W W' _ _ _ _ _ _ _ _ τ τ' π π' h h' e
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (G).Extension := borel _
  have : BorelSpace (G).Extension := ⟨rfl⟩
  obtain ⟨ht, _⟩ := h.2.2.2
  obtain ⟨ht', _⟩ := h'.2.2.2
  let μ : Measure (G).Extension := Measure.haar
  apply CharacterSeparation.nonempty_equiv_of_distribution_eq μ ht ht' h.1 h'.1
  ext f
  refine IsKPCharacterLift.distribution_eq_on_power_test hζ hH hr hψ D ε
    (h.of_equiv_right e) h' μ ht ht' f ?_
  rw [kpGoodRegularNonpowers_eq_empty hζ hH hr hψ support hr' h1]
  simp

end Langlands.KazhdanPatterson

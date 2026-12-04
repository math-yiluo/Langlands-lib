import Langlands.Covering.KazhdanPatterson.KPUnramifiedSphericalLine
import Langlands.KTheory.HilbertNormResidueLocalLawsProof
import Langlands.Representation.Plancherel.LocalFieldUnits

/-! # The unramified line in a genuine principal series: proof -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GaloisCohomology (UnitsModPow mem_unitsPow)
open GeneralLinear.Iwasawa (diagonalUnits)
open ValuativeRel

attribute [local instance] trivialCoefficientAction

universe u

/-- In both conventions for the Hilbert symbol, skew symmetry holds and the left radical is
the subgroup of `n`-th powers. -/
private theorem hilbertPairing_skew_and_radical {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} [NeZero n]
    (hζ : (primitiveRoots n F).Nonempty) (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = KTheory.hilbertNormResiduePairing hζ ∨
      H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) :
    (∀ a b, H b a = (H a b)⁻¹) ∧ (∀ a : Fˣ, (∀ b, H a b = 1) ↔ ∃ w : Fˣ, w ^ n = a) := by
  let s := KTheory.hilbertNormResiduePairing hζ
  have hskew (a b : Fˣ) : s b a = (s a b)⁻¹ :=
    eq_inv_of_mul_eq_one_right (KTheory.hilbertNormResidue_mul_swap hζ a b)
  have hrad (a : Fˣ) : (∀ b, s a b = 1) ↔ ∃ w : Fˣ, w ^ n = a := by
    constructor
    · intro ha
      let q := KTheory.pairingOnUnitPowerQuotient n s
      have hq : Function.Injective q := (KTheory.hilbertNormResidue_localLaws.{u} hζ).2.1
      have hqa : q (a : UnitsModPow F n) = 1 :=
        QuotientGroup.monoidHom_ext _ (MonoidHom.ext fun b => ha b)
      exact mem_unitsPow.mp ((QuotientGroup.eq_one_iff a).mp ((map_eq_one_iff q hq).mp hqa))
    · rintro ⟨w, rfl⟩ b
      rw [map_pow, MonoidHom.pow_apply, hA]
  rcases hH with rfl | rfl
  · exact ⟨hskew, hrad⟩
  · refine ⟨fun a b => ?_, fun a => ?_⟩
    · change (s b a)⁻¹ = ((s a b)⁻¹)⁻¹
      rw [hskew]
    · simpa only [s, MonoidHom.inv_apply, inv_eq_one] using hrad a

/-- If `|n|_F = 1`, then `n` is nonzero in the residue field. -/
private theorem residue_natCast_ne_zero {F : Type u} [Field F] [ValuativeRel F]
    [TopologicalSpace F] [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
    (h : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1) : (n : 𝓀[F]) ≠ 0 := by
  let a := Units.mk0 (n : F) hn
  have ha : Langlands.Plancherel.fieldNormUnits F a = 1 := by
    apply Units.ext
    apply NNReal.eq
    exact (Langlands.Plancherel.fieldNormUnits_val F a).trans h
  have hU : a ∈ FML.unitGroup F := by
    rw [← Langlands.Plancherel.fieldNormUnits_ker F, MonoidHom.mem_ker]
    exact ha
  have hv : valuation F ((n : 𝒪[F]) : F) = 1 :=
    (Valuation.mem_unitGroup_iff F (valuation F) a).mp hU
  have hu : IsUnit (n : 𝒪[F]) := (Valuation.integer.integers (valuation F)).isUnit_of_one' hv
  have hr := hu.map (IsLocalRing.residue 𝒪[F])
  rw [map_natCast] at hr
  exact hr.ne_zero

/-- Kazhdan–Patterson, the canonical-extension paragraph of §I.1 and Lemma I.1.3. -/
theorem kpUnramifiedPrincipalSeries : KPUnramifiedPrincipalSeriesStatement.{u} := by
  intro F _ _ _ _ r n _ hζ hn H hH c hc ψ hψ hr habs hA σ hσ D ε hD ω _ hωε hunr hnorm
  obtain ⟨hskew, hrad⟩ := hilbertPairing_skew_and_radical hζ hA H hH
  have hmax := isMaximalCommutative_kpTameInducingSubgroup σ H c hσ hζ hH
    (residue_natCast_ne_zero hn habs)
  obtain ⟨P₀, ⟨hP₀ω, hP₀c⟩, huniq⟩ :=
    existsUnique_isCanonicalTame σ D hn H c hA hσ hmax hskew hrad hD ε ω hωε hunr hnorm
  refine ⟨⟨P₀, ⟨hP₀ω, hP₀c⟩, huniq⟩, fun P hP => ⟨?_, fun hPc => ?_⟩⟩
  · exact KPPrincipalSeriesCharacter.rank_fixedVectors_principalSeries_eq_one σ D hn H c hA hσ
      hskew hr hD P₀ P hP₀c (hP.trans hP₀ω.symm)
  · exact KPPrincipalSeriesCharacter.existsUnique_scalarValue_eq_one σ D hn H c hA hσ hskew hr hD
      P hPc

end Langlands.KazhdanPatterson

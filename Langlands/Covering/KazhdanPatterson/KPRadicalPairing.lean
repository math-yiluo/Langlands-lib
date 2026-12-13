import Langlands.Covering.KazhdanPatterson.KPTwoBlockOrbitalVanishing
import Langlands.Covering.KazhdanPatterson.KPCartanCompression
import Langlands.Covering.KazhdanPatterson.KPMaximalRay
import Langlands.Covering.KazhdanPatterson.KPQuasicuspidalMaximalJacquet
import Langlands.Covering.KazhdanPatterson.KPJacquetAdmissibilityProof
import Langlands.Covering.KazhdanPatterson.KPEllipticTestCoefficient
import Langlands.BaseChange.PadicSquareIntegrableNotInduced
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDiscreteCoefficientConstantTerm
import Langlands.Representation.Exponents.NormalizedIwahoriEigenCoefficient

/-! # The discrete series radical pairing on a locally split cover -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear (BlockShape)
open Jacquet MeasureTheory Filter Aubert.General BaseChange _root_.Topology
open NormalizedTwoCocycle.Extension (projection)
open HarishChandraSchwartz.DiscreteConstantTerm
open scoped ENNReal

attribute [local instance] trivialCoefficientAction

private theorem centralExponent_eigenvalue {M : Type} [Group M] [TopologicalSpace M]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ M V)
    (χ : Subgroup.center M →* ℂˣ) (hχ : IsCentralExponent ρ χ) (z : Subgroup.center M) :
    Module.End.HasEigenvalue (ρ z.val) (χ z : ℂ) := by
  have hne : (generalizedCentralCharacterSpace ρ χ).toSubmodule ≠ ⊥ := by
    intro hzero
    exact hχ.2 (Subrepresentation.toSubmodule_injective hzero)
  obtain ⟨v, hv, hvzero⟩ := (Submodule.ne_bot_iff _).mp hne
  obtain ⟨d, hd⟩ := (mem_generalizedCentralCharacterSpace ρ χ v).mp hv
  apply Module.End.hasEigenvalue_of_hasGenEigenvalue (k := d)
  apply Module.End.hasGenEigenvalue_iff.mpr
  refine (Submodule.ne_bot_iff _).mpr ⟨v, ?_, hvzero⟩
  rw [Module.End.mem_genEigenspace_nat, LinearMap.mem_ker]
  exact hd z

section Maximal

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

local notation "E" => σ.Extension
local notation "Q" => E ⧸ Subgroup.center E

set_option maxHeartbeats 1500000 in
/-- The strict estimate underlying the closed-disc bound for a maximal Jacquet ray,
formulated for exponents of the normalized Jacquet functor. -/
theorem norm_kpMaximalJacquetExponent_lt_one (i : Fin (m + 1 - 1)) :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
    letI := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
    letI := D.locallyCompactSpace
    letI := D.nonarchimedeanGroup
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : SmoothRep.{0, 0, 0} ℂ E),
      IsSquareIntegrableModCenter π.representation μ →
      let B := kpMaximalJacquetShape (m + 1) i
      let T := kpParabolicTriple σ D hn B
      let z : Subgroup.center T.M :=
        ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
      ∀ χ, IsCentralExponent ((normalizedJacquetFunctor T.U T.M T.closed_U T.normalizes).obj π).representation χ →
        ‖(χ z : ℂ)‖ < 1 := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  let : MeasurableSpace Q := borel Q
  let : BorelSpace Q := ⟨rfl⟩
  intro μ _ π hπ B T z χ hχ
  let O := kpOppositeParabolicTriple σ D hn B
  let e := normalizedJacquetOrdinaryEquiv T.U T.M T.closed_U T.normalizes π
  let a := (χ z : ℂ)
  obtain ⟨w, hw⟩ := (centralExponent_eigenvalue _ χ hχ z).exists_hasEigenvector
  let v := e.toIntertwiningMap w
  have hv : v ≠ 0 := fun h => hw.2 (e.toLinearEquiv.injective (h.trans (map_zero e.toLinearEquiv).symm))
  let q : ℂ := T.inverseHalfModulus z.val
  have hq : q ≠ 0 := Units.ne_zero _
  have he : q • action π.representation T.U T.M T.normalizes z.val v = a • v := by
    have H := congrArg e.toIntertwiningMap hw.apply_eq_smul
    rw [e.toIntertwiningMap.isIntertwining, map_smul] at H
    exact H
  have he' : action π.representation T.U T.M T.normalizes z.val v = (q⁻¹ * a) • v := by
    rw [mul_smul, ← he, inv_smul_smul₀ hq]
  obtain ⟨L, hvL⟩ := Jacquet.isSmooth_action π.representation T.U T.M T.normalizes π.isSmooth v
  obtain ⟨W, hW, hWL⟩ := isOpen_induced_iff.mp L.isOpen
  have h1 : (1 : σ.Extension) ∈ W := by
    have : (1 : T.M) ∈ (Subtype.val : T.M → σ.Extension) ⁻¹' W := by
      rw [hWL]
      exact L.one_mem
    exact this
  obtain ⟨K, hK, hKW, hdata⟩ := exists_kpBlockIwahoriContractions σ D hn W (hW.mem_nhds h1)
  have hvK : v ∈ fixedVectors (action π.representation T.U T.M T.normalizes)
      (K.toSubgroup.comap T.M.subtype) := by
    intro x
    have hx : (x : T.M) ∈ (L : Set T.M) := by rw [← hWL]; exact hKW x.property
    exact hvL ⟨x.val, hx⟩
  obtain ⟨b, hb, hmono⟩ := kpLeviPrefixUniformizerPower_strictProjection σ hn i
  have h := (hdata B).2.2 z b hb hmono
  have hidx : ‖q‖ ^ 2 = (iwahoriIndex K T.U z.val : ℝ) :=
    norm_closedInverseHalfCharacter_sq hK T.closed_U T.M T.normalizes z.val h.upper
  have hi : 1 < iwahoriIndex K T.U z.val := by
    have hq' : 1 < ‖q‖ := one_lt_norm_maximal_inverseHalfModulus σ D hn i
    have hi' : (1 : ℝ) < iwahoriIndex K T.U z.val := by nlinarith
    exact_mod_cast hi'
  have hc : ∀ x ∈ T.M, x * z.val.val = z.val.val * x := fun x hx =>
    congrArg Subtype.val (Subgroup.mem_center_iff.mp z.property ⟨x, hx⟩)
  obtain ⟨hadm, c, hL⟩ := hπ
  have hbound := iwahoriIndex_mul_enorm_sq_lt_one μ π.representation π.isSmooth c K hK
    T.U T.M O.U T.closed_U T.normalizes O.normalizes (kpParabolicTriple_unique_factors σ D hn B)
    (center_le_leviPreimage B σ) z.val.val z.val.val h h.isWeakIwahoriContraction
    (Commute.refl _) hc hc (hadm.2 K) (q⁻¹ * a) (q⁻¹ * a) v hv hvK he' he' hi hL
  have hreal : (iwahoriIndex K T.U z.val : ℝ) * ‖q⁻¹ * a‖ ^ 2 < 1 := by
    apply ENNReal.ofReal_lt_one.mp
    rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast,
      ENNReal.ofReal_pow (norm_nonneg _), ofReal_norm]
    exact hbound
  rw [norm_mul, norm_inv, mul_pow, inv_pow, ← mul_assoc, ← hidx,
    mul_inv_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hq)), one_mul] at hreal
  exact (sq_lt_one_iff₀ (norm_nonneg _)).mp hreal

/-- Absolute integrability of smooth matrix coefficients on every lifted standard
two-block radical. -/
def HasIntegrableKPRadicalCoefficients {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ E V) : Prop :=
  letI := D.topology
  letI : MeasurableSpace E := borel E
  ∀ B : BlockShape (m + 1), B.length = 2 →
    let U := (kpParabolicTriple σ D hn B).U
    ∀ (ν : Measure U) [ν.IsHaarMeasure] (v : V) (ℓ : SmoothDual π),
      Integrable (fun u : U => ℓ.val (π u.val v)) ν

set_option maxHeartbeats 1500000 in
/-- Evaluation on a representation and its contragredient has zero radical
pairing because both normalized Jacquet modules have strictly contracting exponents. -/
theorem hasZeroKPTwoBlockConstantTerms_of_radicalIntegrability :
    letI := D.topology
    letI := D.isTopologicalGroup
    letI : MeasurableSpace Q := borel Q
    letI : BorelSpace Q := ⟨rfl⟩
    ∀ (μ : Measure Q) [μ.IsHaarMeasure] (π : SmoothRep.{0, 0, 0} ℂ E),
      IsSquareIntegrableModCenter π.representation μ →
      HasIntegrableKPRadicalCoefficients σ D hn π.representation →
      ∀ (d : ℝ) (v : π) (ℓ : SmoothDual π.representation),
        HasZeroKPTwoBlockConstantTerms σ D hn (ellipticTestCoefficient π.representation d v ℓ) := by
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F (m + 1)
  let := LocalFieldTopology.generalLinear_nonarchimedean F (m + 1)
  let := D.locallyCompactSpace
  let := D.nonarchimedeanGroup
  have := LocalFieldTopology.generalLinear_t2Space F (m + 1)
  have := D.t2Space
  have : NeZero n := ⟨fun h => hn (by simp [h])⟩
  have := localSplit_secondCountableTopology σ D
  have : SecondCountableTopology Q :=
    IsOpenQuotientMap.secondCountableTopology QuotientGroup.isOpenQuotientMap_mk
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro μ _ π hπ hint d v ℓ B hB
  obtain ⟨k, hk, hkr, hkeq⟩ := B.exists_eq_ofPair_of_length_eq_two hB
  let i : Fin (m + 1 - 1) := ⟨k - 1, by omega⟩
  have hshape : B = kpMaximalJacquetShape (m + 1) i := by
    have hki : i.val + 1 = k := Nat.sub_add_cancel hk
    simp only [kpMaximalJacquetShape, hki, hkeq]
  rw [hshape]
  let B := kpMaximalJacquetShape (m + 1) i
  let T := kpParabolicTriple σ D hn B
  intro U ν _ x y
  let : MeasurableSpace E := borel E
  have : BorelSpace E := ⟨rfl⟩
  have := kpCentralQuotient_haar_isMulRightInvariant σ D hn μ
  have := Langlands.isInvInvariant_of_isMulRightInvariant μ
  have hdual : IsSquareIntegrableModCenter π.contragredient.representation μ :=
    (isSquareIntegrableModCentralSubgroup_center_iff _ μ).mp
      (HarishChandraSchwartz.IsSquareIntegrableModCentralSubgroup.smoothContragredient
        (Subgroup.center E) le_rfl μ (compactOpenCofinal_of_nonarchimedean E)
        ((isSquareIntegrableModCentralSubgroup_center_iff _ μ).mpr hπ))
  have : LocallyCompactSpace U := T.closed_U.locallyCompactSpace
  have : SecondCountableTopology U := TopologicalSpace.Subtype.secondCountableTopology _
  have : TopologicalSpace.MetrizableSpace U := TopologicalSpace.metrizableSpace_of_t3_secondCountable _
  have : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let e := kpRadicalLinearEquiv hn B σ D
  have : ν.IsMulRightInvariant := by
    constructor
    intro u
    have hmul : (· * u) = (u * ·) := by
      funext w
      apply e.injective
      rw [map_mul, map_mul]
      exact Subtype.ext (B.mul_comm_of_mem_unipotentSubgroup rfl (e w).property (e u).property)
    rw [hmul, map_mul_left_eq_self]
  let z : Subgroup.center T.M :=
    ⟨kpLeviPrefixUniformizerPower σ B 1, kpLeviPrefixUniformizerPower_mem_center σ B 1⟩
  have hp := radicalPairing_eq_zero_of_strict (A₁ := π) (A₂ := π.contragredient)
    (p := (smoothDualPairing π.representation).flip) T.M T.closed_U T.normalizes
    (mu := ν) (hint B rfl ν) (fun g v ℓ => smoothDualPairing_invariant g ℓ v)
    (kpJacquetAdmissibility F _ _ σ D hn B π hπ.1)
    (kpJacquetAdmissibility F _ _ σ D hn B π.contragredient hdual.1) z
    (norm_kpMaximalJacquetExponent_lt_one σ D hn i μ π hπ)
    (norm_kpMaximalJacquetExponent_lt_one σ D hn i μ π.contragredient hdual)
    (π.representation y v) (smoothContragredient π.representation x⁻¹ ℓ)
  let c (u : U) := ℓ.val (π.representation (x * u.val * y) v)
  have hzero : (∫ u, c u ∂ν) = 0 := by
    have he (u : U) : c u = (smoothContragredient π.representation x⁻¹ ℓ).val
        (π.representation u.val (π.representation y v)) := by
      change ℓ.val (π.representation (x * u.val * y) v) =
        ℓ.val (π.representation x⁻¹⁻¹ (π.representation u.val (π.representation y v)))
      rw [inv_inv, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    simp_rw [he]
    exact hp
  change (∫ u, (d : ℂ) * star (c u) ∂ν) = 0
  have hstar : (∫ u, star (c u) ∂ν) = star (∫ u, c u ∂ν) := integral_conj (f := c)
  rw [integral_const_mul, hstar, hzero, star_zero, mul_zero]

end Maximal

end Langlands.KazhdanPatterson

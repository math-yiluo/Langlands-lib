import Langlands.BaseChange.KappaSupercuspidalCoefficientOrbitalStatement
import Langlands.BaseChange.GeneralLinearFiniteAlgebra
import Langlands.BaseChange.SupercuspidalCoefficientEllipticMatchingReduction
import Langlands.BaseChange.SupercuspidalCuspFormReduction
import Langlands.JacquetLanglands.EllipticCoefficientLocalSupport
import Langlands.Representation.Character.TransportProof
import Mathlib.MeasureTheory.Integral.Prod

/-! # Schur smearing for the determinant-weighted elliptic coefficient integral

This module proves `KappaSupercuspidalCoefficientOrbitalStatement`. For a test function `f`,
the operator `π(f) ∘ A` factors through the fixed vectors of a compact open subgroup in the
kernel of `κ ∘ det`, and the central formal degree Schur relations integrate its finite-rank
decomposition (`conjugatedTwistedTestIntegral`). The uniform compact support of conjugate
coefficients near a regular elliptic element (`exists_open_eq_orbitCoefficient`) justifies
exchanging the integrations over `G` and `G ⧸ Z` (`exists_open_weightedIntegral_mul_trace`).
A smooth functional and a vector with nonzero pairing then determine the local value of the
twisted distribution. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1300000

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands EllipticCoefficient
open Filter Set _root_.Topology
open SupercuspidalCutoff (isLocallyConstant_coeff)

section Smearing

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

set_option hygiene false in
local notation "G" => GeneralLinear n F
set_option hygiene false in
local notation "Q" => G ⧸ Subgroup.center G

attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Q] [BorelSpace Q]
  {V : Type*} [AddCommGroup V] [Module ℂ V] (π : Representation ℂ G V)
  (μ : Measure Q) [μ.IsHaarMeasure]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [MeasurableSpace G] [BorelSpace G] [MeasurableSpace Q] [BorelSpace Q] in
/-- The intertwining relation `π(x) A = κ(det x) A π(x)` applied to a vector. -/
private theorem kappa_apply (κ : Fˣ →* Circle) {A : Module.End ℂ V}
    (hA : IsKappaIntertwiner κ π A) (x : G) (v : V) :
    π x (A v) = (κ (GeneralLinear.determinant x) : ℂ) • A (π x v) :=
  DFunLike.congr_fun (hA.2 x) v

omit [BorelSpace Q] [μ.IsHaarMeasure] in
/-- Schur orthogonality for a fixed test function: the function
`xZ ↦ ℓ(π(x)⁻¹ π(f) A π(x) v)` on the central quotient has integral
`d⁻¹ ℓ(v) tr(π(f) A)`. -/
private theorem conjugatedTwistedTestIntegral
    (κ : Fˣ →* Circle) (hκ : IsLocallyConstant κ) {A : Module.End ℂ V}
    (hA : IsKappaIntertwiner κ π A) (ν : Measure G) [ν.IsHaarMeasure]
    [ν.IsMulRightInvariant] (hπ : IsAdmissible π) {d : ℝ}
    (hd : IsCentralFormalDegree μ π d) (f : SchwartzBruhat G) (v : V) (ℓ : SmoothDual π) :
    ∃ a : Q → ℂ, (∀ x : G, a (QuotientGroup.mk x) =
      ℓ.val (π x⁻¹ (Hecke.integratedAction ν π hπ.1 f (A (π x v))))) ∧
      ∫ q, a q ∂μ = (d : ℂ)⁻¹ * ℓ.val v * twistedDistribution ν π hπ A f := by
  classical
  let κG := κ.comp (GeneralLinear.determinant (n := n) (R := F))
  have hκG : IsLocallyConstant κG := hκ.comp_continuous
    (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous
  let U : OpenSubgroup G := ⟨κG.ker, hκG.isOpen_fiber 1⟩
  obtain ⟨K, hKU, -, hK⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance G {f} U
  have hf := hK f (Finset.mem_singleton_self f)
  let S := fixedVectors π K.toSubgroup
  let : FiniteDimensional ℂ S := hπ.2 K
  let a := Hecke.integratedActionToFixed ν π hπ.1 hf
  let b := Module.finBasis ℂ S
  let I := Fin (Module.finrank ℂ S)
  let w (i : I) : V := (b i : V)
  have ha (k : K) (u : V) : a (π (k.val)⁻¹ u) = a u := by
    apply Subtype.ext
    change Hecke.integratedAction ν π hπ.1 f (π (k.val)⁻¹ u) = _
    rw [Character.integratedAction_right_input, inv_inv]
    exact congrArg (fun g => Hecke.integratedAction ν π hπ.1 g u)
      (((Hecke.TestFunction.mem_biInvariant_iff _ _ f).mp hf).2 k)
  let forms (i : I) : SmoothDual π :=
    ⟨(b.coord i).comp (a.comp A), by
      change IsSmoothVector π.dual ((b.coord i).comp (a.comp A))
      refine ⟨K, fun k => ?_⟩
      apply LinearMap.ext
      intro u
      change b.coord i (a (A (π (k.val)⁻¹ u))) = b.coord i (a (A u))
      have hk : κ (GeneralLinear.determinant k.val) = 1 := hKU k.property
      have hk' : (κ (GeneralLinear.determinant (k.val)⁻¹) : ℂ) = 1 := by
        rw [map_inv, map_inv, hk, inv_one, Circle.coe_one]
      have h := kappa_apply π κ hA (k.val)⁻¹ u
      rw [hk', one_smul] at h
      rw [← h, ha]⟩
  have hsum (u : V) : Hecke.integratedAction ν π hπ.1 f (A u) =
      ∑ i : I, (forms i).val u • w i := by
    change S.subtype (a (A u)) = _
    calc
      S.subtype (a (A u)) = S.subtype (∑ i : I, b.coord i (a (A u)) • b i) :=
        congrArg S.subtype (b.sum_repr (a (A u))).symm
      _ = _ := by simp only [map_sum, map_smul]; rfl
  choose ψ hψ hInt hval using fun i : I => hd.2 v (w i) (forms i) ℓ
  refine ⟨fun q => ∑ i : I, ψ i q, fun x => ?_, ?_⟩
  · simp only [hψ]
    rw [hsum, map_sum, map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, map_smul, smul_eq_mul]
  · rw [integral_finsetSum Finset.univ (fun i _ => hInt i)]
    simp_rw [hval, ← Finset.mul_sum]
    congr 1
    rw [twistedDistribution_apply, FiniteRankEnd.trace_eq_of_factorization _ (a.comp A)
      S.subtype rfl, LinearMap.trace_eq_matrix_trace ℂ b, Matrix.trace]
    simp only [forms, w, Matrix.diag_apply, LinearMap.toMatrix_apply, Module.Basis.coord_apply,
      LinearMap.comp_apply]
    rfl

/-- The character `κ ∘ det`, trivial on the center, as a character of the central quotient. -/
private def quotientWeight (κ : Fˣ →* Circle)
    (hZ : ∀ z : Subgroup.center G, κ (GeneralLinear.determinant z.val) = 1) : Q →* Circle :=
  QuotientGroup.lift _ (κ.comp GeneralLinear.determinant) (fun z hz => hZ ⟨z, hz⟩)

/-- Smearing near a regular elliptic element `γ`: the inverse-weighted conjugate coefficient
`c γ` is integrable, and on an open neighbourhood `U` of `γ`, every test function `f` supported
in `U` satisfies `(∫ f) * (∫ c γ) = d⁻¹ ℓ(v) tr(π(f) A)` for every Haar measure on `G`. -/
private theorem exists_open_weightedIntegral_mul_trace [CharZero F]
    (hn : 0 < n) (hπ : GeneralLinear.IsSupercuspidal π)
    (κ : Fˣ →* Circle) (hκ : IsLocallyConstant κ)
    (hZ : ∀ z : Subgroup.center G, κ (GeneralLinear.determinant z.val) = 1)
    {A : Module.End ℂ V} (hA : IsKappaIntertwiner κ π A)
    {d : ℝ} (hd : IsCentralFormalDegree μ π d) (v : V) (ℓ : SmoothDual π)
    (γ : G) (hγ : IsRegularElliptic γ) :
    let c (t : G) (q : Q) := (quotientWeight κ hZ q : ℂ)⁻¹ * orbitCoefficient π (A v) ℓ t⁻¹ q
    ∃ U : Set G, IsOpen U ∧ γ ∈ U ∧ Integrable (c γ) μ ∧
      ∀ (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G),
        Function.support (f : G → ℂ) ⊆ U →
        (∫ t, f t ∂ν) * (∫ q, c γ q ∂μ) =
          (d : ℂ)⁻¹ * ℓ.val v * twistedDistribution ν π hπ.1 A f := by
  intro c
  let : IsClosed (Subgroup.center G : Set G) := by
    rw [Subgroup.coe_center, ← Set.centralizer_univ]
    exact Set.isClosed_centralizer _
  have hκQ : Continuous (quotientWeight κ hZ) :=
    (QuotientGroup.isOpenQuotientMap_mk (N := Subgroup.center G)).continuous_comp_iff.mp
      (hκ.continuous.comp (GeneralLinear.determinantContinuous (n := n) (R := F)).continuous)
  have hw : Continuous (fun q : Q => (quotientWeight κ hZ q : ℂ)⁻¹) :=
    (continuous_subtype_val.comp hκQ).inv₀ (fun q => Circle.coe_ne_zero (quotientWeight κ hZ q))
  obtain ⟨U, hU, hγU, C, hC, hUC⟩ := exists_open_eq_orbitCoefficient π (A v) ℓ hn hπ
    γ⁻¹ (isRegularElliptic_inv hγ)
  have hcs (t : G) (ht : t⁻¹ ∈ U) : Function.support (c t) ⊆ C :=
    fun _ h => (hUC t⁻¹ ht).1 (right_ne_zero_of_mul h)
  have hc : Continuous (fun p : G × Q => c p.1 p.2) := (hw.comp continuous_snd).mul
    ((isLocallyConstant_coeff π ℓ.val hπ.1.1 (A v)).continuous.comp continuous_conjugate_inv)
  refine ⟨(fun t : G => t⁻¹) ⁻¹' U, hU.preimage continuous_inv, hγU, ?_, ?_⟩
  · apply (hc.comp (continuous_const.prodMk continuous_id)).integrable_of_hasCompactSupport
    exact HasCompactSupport.of_support_subset_isCompact hC (hcs γ hγU)
  intro ν _ f hf
  let : ν.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure ν
  let : ν.IsMulRightInvariant := generalLinear_haar_rightInvariant F n ν
  obtain ⟨a, ha, hval⟩ := conjugatedTwistedTestIntegral π μ κ hκ hA ν hπ.1 hd f v ℓ
  let m (p : G × Q) := f p.1 * c p.1 p.2
  have hm : Continuous m := (f.continuous.comp continuous_fst).mul hc
  have hms : HasCompactSupport m := HasCompactSupport.intro (f.hasCompactSupport.prod hC)
    fun p hp => by
      by_contra hne
      have hfne : f p.1 ≠ 0 := left_ne_zero_of_mul hne
      exact hp ⟨subset_tsupport _ hfne, hcs p.1 (hf hfne) (right_ne_zero_of_mul hne)⟩
  have hinner (q : Q) : ∫ t, m (t, q) ∂ν = a q := by
    induction q using Quotient.inductionOn with
    | h x =>
      rw [ha]
      let L := ℓ.val.comp (π x⁻¹)
      change _ = L (Hecke.integratedAction ν π hπ.1.1 f (A (π x v)))
      rw [Hecke.integratedAction_dual]
      refine integral_congr_ae (Eventually.of_forall fun t => ?_)
      change f t * ((κ (GeneralLinear.determinant x) : ℂ)⁻¹ *
        ℓ.val (π (x⁻¹ * t⁻¹ * x)⁻¹ (A v))) = f t * L (π t (A (π x v)))
      have hconj : (x⁻¹ * t⁻¹ * x)⁻¹ = x⁻¹ * t * x := by group
      have hmove : A (π x v) = (κ (GeneralLinear.determinant x) : ℂ)⁻¹ • π x (A v) := by
        rw [kappa_apply π κ hA x v, smul_smul,
          inv_mul_cancel₀ (Circle.coe_ne_zero _), one_smul]
      rw [hconj, hmove, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
      simp only [L, LinearMap.comp_apply, map_smul, smul_eq_mul]
  have hconst (t : G) : ∫ q, m (t, q) ∂μ = f t * (∫ q, c γ q ∂μ) := by
    by_cases ht : f t = 0
    · simp [m, ht]
    · have heq := (hUC t⁻¹ (hf ht)).2
      simp only [m, c, heq, integral_const_mul]
  calc
    (∫ t, f t ∂ν) * (∫ q, c γ q ∂μ) = ∫ t, ∫ q, m (t, q) ∂μ ∂ν := by
      simp only [hconst, integral_mul_const]
    _ = ∫ q, ∫ t, m (t, q) ∂ν ∂μ := integral_integral_swap (hm.integrable_of_hasCompactSupport hms)
    _ = _ := by simp only [hinner, hval]

end Smearing

/-- The regular elliptic character value is obtained by smearing the weighted coefficient. -/
theorem kappaSupercuspidalCoefficientOrbital : KappaSupercuspidalCoefficientOrbitalStatement := by
  intro F _ _ _ _ _ n hn G Z μ _ κ hκ hZ V _ _ π hπ hIrr d hd A hA γ hγ
  let : T2Space G := LocalFieldTopology.generalLinear_t2Space F n
  let : LocallyCompactSpace G := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let : TotallyDisconnectedSpace G := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let : MeasurableSpace (G ⧸ Z) := centralQuotientMeasurableSpace F n
  let : BorelSpace (G ⧸ Z) := centralQuotientBorelSpace F n
  let : MeasurableSpace G := borel G
  let : BorelSpace G := ⟨rfl⟩
  obtain ⟨ℓ₀, v₀, hℓ₀⟩ := exists_smoothDual_apply_ne_zero π hπ.1.1 hIrr
  let c (v : V) (ℓ : SmoothDual π) (q : G ⧸ Z) :=
    (quotientWeight κ hZ q : ℂ)⁻¹ * orbitCoefficient π (A v) ℓ γ⁻¹ q
  let c₀ := (d : ℂ)⁻¹ * ℓ₀.val v₀
  have hc₀ : c₀ ≠ 0 := mul_ne_zero (inv_ne_zero (Complex.ofReal_ne_zero.mpr hd.1.ne')) hℓ₀
  let Θ := (∫ q, c v₀ ℓ₀ q ∂μ) / c₀
  obtain ⟨U, hU, hγU, -, htrace⟩ :=
    exists_open_weightedIntegral_mul_trace π μ hn hπ κ hκ hZ hA hd v₀ ℓ₀ γ hγ
  have hformula (ν : Measure G) [ν.IsHaarMeasure] (f : SchwartzBruhat G)
      (hf : Function.support (f : G → ℂ) ⊆ U) :
      twistedDistribution ν π hπ.1 A f = Θ * ∫ t, f t ∂ν := by
    have hΘ : c₀ * Θ = ∫ q, c v₀ ℓ₀ q ∂μ := by
      rw [mul_comm, div_mul_cancel₀ _ hc₀]
    apply mul_left_cancel₀ hc₀
    calc
      c₀ * twistedDistribution ν π hπ.1 A f = _ := (htrace ν f hf).symm
      _ = c₀ * (Θ * ∫ t, f t ∂ν) := by rw [← mul_assoc, hΘ, mul_comm]
  refine ⟨Θ, fun ν _ => ⟨U, hU, hγU, hformula ν⟩, fun v ℓ => ?_⟩
  obtain ⟨W, hW, hγW, hInt, hWtrace⟩ :=
    exists_open_weightedIntegral_mul_trace π μ hn hπ κ hκ hZ hA hd v ℓ γ hγ
  refine ⟨c v ℓ, fun x => ?_, hInt, ?_⟩
  · change _ * ℓ.val (π (x⁻¹ * γ⁻¹ * x)⁻¹ (A v)) = _
    rw [show (x⁻¹ * γ⁻¹ * x)⁻¹ = x⁻¹ * γ * x by
      simp only [mul_inv_rev, mul_assoc]
      rfl]
    rfl
  let ν : Measure G := Measure.haar
  obtain ⟨K, hKc, hKo, hγK, hKW⟩ := exists_isCompact_isClopen_subset (hU.inter hW) ⟨hγU, hγW⟩
  let f := Hecke.TestFunction.characteristic hKo hKc
  have hf : Function.support (f : G → ℂ) = K := Hecke.TestFunction.support_characteristic hKo hKc
  have hνK : (∫ y, f y ∂ν) ≠ 0 := by
    change (∫ y, K.indicator (fun _ => (1 : ℂ)) y ∂ν) ≠ 0
    rw [integral_indicator_const _ hKo.1.measurableSet, Measure.real, Complex.real_smul, mul_one]
    exact Complex.ofReal_ne_zero.mpr
      (ENNReal.toReal_pos (hKo.2.measure_pos ν ⟨_, hγK⟩).ne' hKc.measure_lt_top.ne).ne'
  have hWf : Function.support (f : G → ℂ) ⊆ W := hf ▸ hKW.trans Set.inter_subset_right
  have hUf : Function.support (f : G → ℂ) ⊆ U := hf ▸ hKW.trans Set.inter_subset_left
  apply mul_left_cancel₀ hνK
  rw [hWtrace ν f hWf, hformula ν f hUf]
  ring

end Langlands.BaseChange

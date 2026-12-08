import Langlands.Covering.KazhdanPatterson.KPComplexLongIntertwiningInjective
import Langlands.Representation.Archimedean.ComplexTemperedSortedReduction
import Langlands.Representation.Archimedean.ComplexSmoothCompactFiniteDensity
import Langlands.Representation.Archimedean.SmoothDerivativeCompleteness
import Langlands.Global.RankinSelberg.ComplexPrincipalSeriesWordBound
import Langlands.Global.RankinSelberg.ComplexStandardCompactFinite

/-!
# Surjectivity of the long intertwining integral on the exceptional principal series

For `m + 1 ≤ n` the long intertwining integral maps the exceptional principal series onto the
principal series of the reversed characters. On `U(m+1)`-finite vectors it is an injective
`(𝔤, K)`-intertwining map into an irreducible module (the reversed characters are a permutation
of pairwise unlinked characters whose standard module is irreducible), hence bijective. The
inverse, followed by the inclusion into the smooth vectors of the compact Banach model of the
exceptional standard module, is bounded by finitely many derivative seminorms
(`complexPrincipalSeriesWordBound`) and so extends continuously to all smooth vectors of the
reversed standard module. Restricted to `U(m+1)`, the long intertwining integral of the extension
agrees with the identity on the dense `U(m+1)`-finite vectors and is continuous for the supremum
norm, so it is the identity.
-/

noncomputable section

open MeasureTheory Filter
open scoped TensorProduct NNReal Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson.ComplexExceptional

attribute [local instance 100] LieRing.ofAssociativeRing

open Langlands.Archimedean
open Langlands.Archimedean.DerivativeSmoothVectors (derivativeCLM derivativeCLM_apply toSmooth
  isEmbedding_derivativeCoordinates completeSpace_of_isContinuousRepresentation_units
  complexSmoothCompactFiniteDensity)
open Langlands.GeneralLinear (upperUnipotent weylLong)
open Langlands.LocalFactor.Archimedean (ComplexCharacterData)
open Langlands.HarmonicAnalysis (AdditiveHaarMeasure)
open Global.RankinSelbergGlobal.ComplexJacquetUnipotentMeasure (entryHaar)
open Global.RankinSelbergGlobal.ComplexCompactDirac (compactSmoothInclusion standardDirection
  derivativeCLM_standardWord complexPrincipalSeriesWordBound)

local instance longIntertwiningSurjectiveNMeasurable (m : ℕ) :
    MeasurableSpace (upperUnipotent m ℂ) := borel _
local instance longIntertwiningSurjectiveNBorel (m : ℕ) : BorelSpace (upperUnipotent m ℂ) := ⟨rfl⟩

local instance (priority := high) longIntertwiningSurjectiveCarrierNormed (k : ℕ)
    (ds : List ComplexCharacterData) :
    NormedAddCommGroup (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.Carrier k ds) :=
  Submodule.normedAddCommGroup
    (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.closureSubmodule (n := k) ds)

/-- The normed-space structure of the compact Banach model, stated directly so that instance
search does not first try (and time out on) the `C⋆`-algebra route at `m + 1`. -/
local instance (priority := high) longIntertwiningSurjectiveCarrierNormedSpace (k : ℕ)
    (ds : List ComplexCharacterData) :
    NormedSpace ℂ (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.Carrier k ds) :=
  Submodule.normedSpace _

variable {m : ℕ} {χ : ℕ → ℂˣ →* ℂˣ} (hχ : ∀ i, Continuous (χ i)) {n : ℕ} (hn : 0 < n)
  (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ)))

/-! ## Bijectivity on `U(m+1)`-finite vectors -/

include hn hexc in
/-- The `U(m+1)`-finite vectors of the standard module of the reversed exceptional characters
form an irreducible `(𝔤, K)`-module. -/
theorem isIrreducibleGKModule_reverse (hmn : m + 1 ≤ n) :
    IsIrreducibleGKModule (complexStandardRep (m + 1) (exceptionalData m χ hχ).reverse)
      (complexStandardLie (m + 1) (exceptionalData m χ hχ).reverse) :=
  complexStandardIrreducible_of_perm (m + 1) (exceptionalData m χ hχ).reverse
    (exceptionalData m χ hχ) length_exceptionalData (List.reverse_perm _).symm
    (isComplexUnlinked_exceptionalData hmn hexc)
    (complexStandardIrreducibleCriterion (m + 1) (exceptionalData m χ hχ) length_exceptionalData
      (isComplexLanglandsOrdered_exceptionalData hn hexc)
      (isComplexUnlinked_exceptionalData hmn hexc))

/-- The long intertwining integral is surjective on `U(m+1)`-finite vectors. -/
theorem surjective_longIntertwiningKFinite (hmn : m + 1 ≤ n) :
    Function.Surjective (longIntertwiningKFinite hχ hn hexc) := by
  refine surjective_of_isComplexStandardIntertwining (m + 1) (isIrreducibleGKModule_reverse hχ hn hexc hmn)
    (isComplexStandardIntertwining_longIntertwiningKFinite hχ hn hexc) fun h0 => ?_
  obtain ⟨f, hf, hne⟩ := exists_kFinite_longIntertwining_ne_zero hχ hn hexc
  have h := congrArg (fun F : kFiniteFunctions
      (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
      (unitaryCompact ℂ (m + 1)) => (F : Langlands.GeneralLinear (m + 1) ℂ → ℂ)
        (weylLong (m + 1) ℂ)) (LinearMap.congr_fun h0 ⟨f, hf⟩)
  simp only [coe_longIntertwiningKFinite, LinearMap.zero_apply, ZeroMemClass.coe_zero,
    Pi.zero_apply] at h
  exact hne (by rw [longIntertwining_entryHaar_eq_phaseIntegral]; exact h)

/-- The long intertwining integral as a linear equivalence between the `U(m+1)`-finite vectors
of the exceptional standard module and of its reverse. -/
def longIntertwiningKFiniteEquiv (hmn : m + 1 ≤ n) :
    kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
        (unitaryCompact ℂ (m + 1)) ≃ₗ[ℂ]
      kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1)) :=
  LinearEquiv.ofBijective (longIntertwiningKFinite hχ hn hexc)
    ⟨injective_longIntertwiningKFinite hχ hn hexc hmn,
      surjective_longIntertwiningKFinite hχ hn hexc hmn⟩

theorem longIntertwiningKFiniteEquiv_apply (hmn : m + 1 ≤ n)
    (f : kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ))
      (unitaryCompact ℂ (m + 1))) :
    longIntertwiningKFiniteEquiv hχ hn hexc hmn f = longIntertwiningKFinite hχ hn hexc f :=
  rfl

/-! ## The inverse in the compact Banach model -/

/-- The inverse of the long intertwining integral on `U(m+1)`-finite vectors, followed by the
inclusion into the smooth vectors of the compact Banach model of the exceptional standard
module. -/
def inverseSmooth (hmn : m + 1 ≤ n) :
    kFiniteFunctions (complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse)
        (unitaryCompact ℂ (m + 1)) →ₗ[ℂ]
      DerivativeSmoothVectors (matrixModel ℂ (m + 1))
        (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
          (exceptionalData m χ hχ)) :=
  (compactSmoothInclusion (exceptionalData m χ hχ)).comp
    (longIntertwiningKFiniteEquiv hχ hn hexc hmn).symm.toLinearMap

theorem isSmoothGKIntertwiner_inverseSmooth (hmn : m + 1 ≤ n) :
    IsSmoothGKIntertwiner ℂ (m + 1)
      (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
        (exceptionalData m χ hχ))
      (complexStandardRep (m + 1) (exceptionalData m χ hχ).reverse)
      (complexStandardLie (m + 1) (exceptionalData m χ hχ).reverse)
      (inverseSmooth hχ hn hexc hmn) := by
  have hA := isComplexStandardIntertwining_longIntertwiningKFinite hχ hn hexc
  have hj := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv
    (n := m + 1) (exceptionalData m χ hχ)
  set e := longIntertwiningKFiniteEquiv hχ hn hexc hmn
  constructor
  · intro k v
    have h : e.symm (complexStandardRep (m + 1) (exceptionalData m χ hχ).reverse k v) =
        complexStandardRep (m + 1) (exceptionalData m χ hχ) k (e.symm v) := by
      apply e.injective
      rw [e.apply_symm_apply, longIntertwiningKFiniteEquiv_apply,
        hA.map_complexStandardRep k (e.symm v), ← longIntertwiningKFiniteEquiv_apply hχ hn hexc hmn,
        e.apply_symm_apply]
    change compactSmoothInclusion _ (e.symm _) = _
    rw [h]
    exact hj.1 k (e.symm v)
  · intro X v
    have h : e.symm (complexStandardLie (m + 1) (exceptionalData m χ hχ).reverse (1 ⊗ₜ[ℝ] X) v) =
        complexStandardLie (m + 1) (exceptionalData m χ hχ) (1 ⊗ₜ[ℝ] X) (e.symm v) := by
      apply e.injective
      rw [e.apply_symm_apply, longIntertwiningKFiniteEquiv_apply,
        hA.map_complexStandardLie (1 ⊗ₜ[ℝ] X) (e.symm v),
        ← longIntertwiningKFiniteEquiv_apply hχ hn hexc hmn, e.apply_symm_apply]
    change compactSmoothInclusion _ (e.symm _) = _
    rw [h]
    exact hj.2 X (e.symm v)

/-- The inverse extends to a continuous linear map between the smooth vectors of the compact
Banach models, with their word-derivative topologies. -/
theorem exists_inverseSmooth_extension (hmn : m + 1 ≤ n) :
    ∃ T : DerivativeSmoothVectors (matrixModel ℂ (m + 1))
          (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
            (exceptionalData m χ hχ).reverse) →L[ℂ]
        DerivativeSmoothVectors (matrixModel ℂ (m + 1))
          (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
            (exceptionalData m χ hχ)),
      ∀ v, T (compactSmoothInclusion (exceptionalData m χ hχ).reverse v) =
        inverseSmooth hχ hn hexc hmn v := by
  set ds := exceptionalData m χ hχ
  let I := matrixModel ℂ (m + 1)
  let R := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1) ds
  let R₁ := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
    ds.reverse
  have hR : IsContinuousRepresentation R :=
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.isContinuousRepresentation ds
  have hR₁ : IsContinuousRepresentation R₁ :=
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.isContinuousRepresentation ds.reverse
  let F := smoothKFinite ℂ (m + 1) R₁
  let e := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.compactFiniteEquiv
    (n := m + 1) ds.reverse
  let j := compactSmoothInclusion (n := m + 1) ds.reverse
  have he : IsSmoothGKIntertwiner ℂ (m + 1) R₁ (complexStandardRep (m + 1) ds.reverse)
      (complexStandardLie (m + 1) ds.reverse) j :=
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.isSmoothGKIntertwiner_compactFiniteEquiv
      ds.reverse
  let f := inverseSmooth hχ hn hexc hmn
  have hf : IsSmoothGKIntertwiner ℂ (m + 1) R (complexStandardRep (m + 1) ds.reverse)
      (complexStandardLie (m + 1) ds.reverse) f :=
    isSmoothGKIntertwiner_inverseSmooth hχ hn hexc hmn
  obtain ⟨S, C, hC, hb⟩ :=
    complexPrincipalSeriesWordBound (m + 1) (Nat.succ_pos m) ds.reverse _ R f hR hf
  let t : F →ₗ[ℂ] DerivativeSmoothVectors I R := f.comp e.symm.toLinearMap
  have ht (v : kFiniteFunctions (complexStandardModule (m + 1) ds.reverse)
      (unitaryCompact ℂ (m + 1))) : t (e v) = f v := congrArg f (e.symm_apply_apply v)
  have htc : Continuous t := by
    apply (isEmbedding_derivativeCoordinates I R).isInducing.continuous_iff.mpr
    apply continuous_pi
    intro Xs
    let l := (derivativeCLM I R Xs).toLinearMap.comp t
    change Continuous l
    apply continuous_of_tendsto_nhds_zero l
    let q (x : F) := C * ∑ Ys ∈ S, ‖derivativeCLM I R₁ (Ys ++ Xs) x.val‖
    have hq : Continuous q := continuous_const.mul (continuous_finsetSum S fun Ys _ =>
      ((derivativeCLM I R₁ (Ys ++ Xs)).continuous.comp continuous_subtype_val).norm)
    have hq₀ : q 0 = 0 := by
      simp only [q, ZeroMemClass.coe_zero, map_zero, norm_zero, Finset.sum_const_zero, mul_zero]
    refine squeeze_zero_norm (fun x => ?_) (hq₀ ▸ hq.continuousAt.tendsto)
    obtain ⟨v, rfl⟩ := e.surjective x
    change ‖derivativeCLM I R Xs (t (e v))‖ ≤ q (e v)
    let w := Xs.foldr (fun X y => standardDirection ds.reverse X y) v
    have hword : derivativeCLM I R [] (f w) = derivativeCLM I R Xs (f v) :=
      derivativeCLM_standardWord R f hf Xs [] v
    rw [ht, ← hword]
    exact (hb w).trans_eq (by
      change C * ∑ Ys ∈ S, ‖derivativeCLM I R₁ Ys (j w)‖ = _
      dsimp only [q]
      apply congrArg (C * ·)
      exact Finset.sum_congr rfl fun Ys _ =>
        congrArg norm (derivativeCLM_standardWord R₁ j he Xs Ys v))
  let t₀ : F →L[ℂ] DerivativeSmoothVectors I R := ⟨t, htc⟩
  let ι : F →L[ℂ] DerivativeSmoothVectors I R₁ := ⟨F.subtype, continuous_subtype_val⟩
  let : CompleteSpace (DerivativeSmoothVectors I R) :=
    completeSpace_of_isContinuousRepresentation_units R hR
  let : IsUniformAddGroup F := F.toAddSubgroup.isUniformAddGroup
  have hι : DenseRange ι := by
    change Dense (Set.range (Subtype.val : F → DerivativeSmoothVectors I R₁))
    rw [Subtype.range_coe]
    exact complexSmoothCompactFiniteDensity (m + 1) _ R₁ hR₁
  exact ⟨t₀.extend ι, fun v =>
    (t₀.extend_eq hι isUniformEmbedding_subtype_val.isUniformInducing (e v)).trans (ht v)⟩

/-! ## The long intertwining integral on smooth vectors -/

include hn hexc in
theorem phaseIntegral_mem_reverse {F : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hF : F ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ)) :
    phaseIntegral (trivialPhase m) lebesgueHaar F ∈
      complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse := by
  have hF' : F ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)) := by
    rw [principalSeries_eq_exceptionalData (hχ := hχ)]
    exact hF
  have h := longIntertwining_mem_entryHaar hχ hn hexc lebesgueHaar hF'
  rw [longIntertwining_entryHaar_eq_phaseIntegral,
    principalSeries_reverse_eq_exceptionalData (hχ := hχ)] at h
  exact h

/-- The long intertwining integral (measure `entryHaar lebesgueHaar (m + 1)`) as a linear map
between the smooth standard modules of the exceptional data and of its reverse. -/
def longIntertwiningSmooth :
    complexStandardModule (m + 1) (exceptionalData m χ hχ) →ₗ[ℂ]
      complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse where
  toFun F := ⟨phaseIntegral (trivialPhase m) lebesgueHaar F, phaseIntegral_mem_reverse hχ hn hexc F.2⟩
  map_add' F H := by
    apply Subtype.ext
    funext g
    change phaseIntegral (trivialPhase m) lebesgueHaar (F.val + H.val) g =
      phaseIntegral (trivialPhase m) lebesgueHaar F.val g +
        phaseIntegral (trivialPhase m) lebesgueHaar H.val g
    simp only [phaseIntegral, Pi.add_apply, add_mul]
    exact integral_add (integrable_trivialPhaseIntegrand hχ hn hexc F.2 g)
      (integrable_trivialPhaseIntegrand hχ hn hexc H.2 g)
  map_smul' c F := by
    apply Subtype.ext
    funext g
    change phaseIntegral (trivialPhase m) lebesgueHaar (c • F.val) g =
      c * phaseIntegral (trivialPhase m) lebesgueHaar F.val g
    simp only [phaseIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]

theorem coe_longIntertwiningSmooth
    (F : complexStandardModule (m + 1) (exceptionalData m χ hχ)) :
    ((longIntertwiningSmooth hχ hn hexc F : complexStandardModule (m + 1)
        (exceptionalData m χ hχ).reverse) : Langlands.GeneralLinear (m + 1) ℂ → ℂ) =
      phaseIntegral (trivialPhase m) lebesgueHaar F :=
  rfl

/-- The compact restriction of a smooth standard vector is the zeroth derivative coordinate of
its image in the compact Banach model. -/
theorem embed_symm_derivativeEquiv (ds : List ComplexCharacterData)
    (x : DerivativeSmoothVectors (matrixModel ℂ (m + 1))
      (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1) ds)) :
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed ds
        ((Global.RankinSelbergGlobal.ComplexStandardCompactBanach.derivativeEquiv ds).symm x) =
      derivativeCLM (matrixModel ℂ (m + 1))
        (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1) ds)
        [] x := by
  rw [← Global.RankinSelbergGlobal.ComplexStandardCompactBanach.toSmooth_derivativeEquiv,
    LinearEquiv.apply_symm_apply, derivativeCLM_apply, iteratedLieDerivative_nil]

include hn hexc in
/-- Supremum-norm bound on `U(m+1)` for the long intertwining integral. -/
theorem exists_norm_embed_longIntertwiningSmooth_le :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ F : complexStandardModule (m + 1) (exceptionalData m χ hχ),
      ‖Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed
          (exceptionalData m χ hχ).reverse (longIntertwiningSmooth hχ hn hexc F)‖ ≤
        C * ‖Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed
          (exceptionalData m χ hχ) F‖ := by
  obtain ⟨C, hC, hb⟩ := exists_norm_phaseIntegral_le lebesgueHaar (exceptionalData m χ hχ)
    (trivialPhase m) (isStrictlyDominant_exponent (hχ := hχ) hn hexc)
  refine ⟨C, hC, fun F => ?_⟩
  set B := ‖Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed
    (exceptionalData m χ hχ) F‖
  have hval (k : Matrix.unitaryGroup (Fin (m + 1)) ℂ) :
      ‖F.val (Unitary.toUnits k)‖ ≤ B := by
    have h := (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed
      (exceptionalData m χ hχ) F).val.norm_coe_le_norm k
    rw [Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed_val,
      Global.RankinSelbergGlobal.ComplexStandardCompactBanach.compactRestriction_apply] at h
    exact h
  change ‖(Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed
    (exceptionalData m χ hχ).reverse (longIntertwiningSmooth hχ hn hexc F)).val‖ ≤ C * B
  refine (ContinuousMap.norm_le _ (mul_nonneg hC (norm_nonneg _))).mpr fun k₀ => ?_
  rw [Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed_val,
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.compactRestriction_apply,
    coe_longIntertwiningSmooth]
  refine hb F F.2 (Unitary.toUnits k₀) B fun k => ?_
  have hk : (k : Langlands.GeneralLinear (m + 1) ℂ) * Unitary.toUnits k₀ =
      Unitary.toUnits (⟨(k : Langlands.GeneralLinear (m + 1) ℂ).val, k.2⟩ * k₀ :
        Matrix.unitaryGroup (Fin (m + 1)) ℂ) := Units.ext rfl
  rw [hk]
  exact hval _

/-! ## Surjectivity on smooth vectors -/

include hn hexc in
/-- Every smooth vector of the reversed standard module is the long intertwining integral of a
smooth vector of the exceptional standard module. -/
theorem exists_phaseIntegral_eq (hmn : m + 1 ≤ n) {h : Langlands.GeneralLinear (m + 1) ℂ → ℂ}
    (hh : h ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ).reverse) :
    ∃ F ∈ complexStandardModule (m + 1) (exceptionalData m χ hχ),
      phaseIntegral (trivialPhase m) lebesgueHaar F = h := by
  set ds := exceptionalData m χ hχ
  let I := matrixModel ℂ (m + 1)
  let R := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1) ds
  let R₁ := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.representation (n := m + 1)
    ds.reverse
  have hR₁ : IsContinuousRepresentation R₁ :=
    Global.RankinSelbergGlobal.ComplexStandardCompactBanach.isContinuousRepresentation ds.reverse
  obtain ⟨T, hT⟩ := exists_inverseSmooth_extension hχ hn hexc hmn
  let eS := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.derivativeEquiv (n := m + 1) ds
  let eS' := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.derivativeEquiv (n := m + 1)
    ds.reverse
  let embed' := Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed (n := m + 1)
    ds.reverse
  let A := longIntertwiningSmooth hχ hn hexc
  let Φ : DerivativeSmoothVectors I R₁ →ₗ[ℂ]
      Global.RankinSelbergGlobal.ComplexStandardCompactBanach.Carrier (m + 1) ds.reverse :=
    embed' ∘ₗ A ∘ₗ eS.symm.toLinearMap ∘ₗ T.toLinearMap
  let Ψ : DerivativeSmoothVectors I R₁ →ₗ[ℂ]
      Global.RankinSelbergGlobal.ComplexStandardCompactBanach.Carrier (m + 1) ds.reverse :=
    embed' ∘ₗ eS'.symm.toLinearMap
  have hΨeq (x : DerivativeSmoothVectors I R₁) : Ψ x = derivativeCLM I R₁ [] x :=
    embed_symm_derivativeEquiv ds.reverse x
  have hΨ : Continuous Ψ := by
    rw [show (Ψ : DerivativeSmoothVectors I R₁ → _) = derivativeCLM I R₁ [] from funext hΨeq]
    exact (derivativeCLM I R₁ []).continuous
  obtain ⟨C, hC, hb⟩ := exists_norm_embed_longIntertwiningSmooth_le hχ hn hexc
  have hΦb (x : DerivativeSmoothVectors I R₁) : ‖Φ x‖ ≤ C * ‖derivativeCLM I R [] (T x)‖ := by
    have h := hb (eS.symm (T x))
    rwa [embed_symm_derivativeEquiv ds (T x)] at h
  have hΦ : Continuous Φ := by
    apply continuous_of_tendsto_nhds_zero Φ
    have hc : Continuous fun x : DerivativeSmoothVectors I R₁ =>
        C * ‖derivativeCLM I R [] (T x)‖ :=
      continuous_const.mul ((derivativeCLM I R []).continuous.comp T.continuous).norm
    refine squeeze_zero_norm hΦb ?_
    have h0 := hc.tendsto 0
    rw [map_zero, map_zero, norm_zero, mul_zero] at h0
    exact h0
  let F' := smoothKFinite ℂ (m + 1) R₁
  have hι : DenseRange (Subtype.val : F' → DerivativeSmoothVectors I R₁) := by
    change Dense (Set.range (Subtype.val : F' → DerivativeSmoothVectors I R₁))
    rw [Subtype.range_coe]
    exact complexSmoothCompactFiniteDensity (m + 1) _ R₁ hR₁
  have hdense : ⇑Φ = ⇑Ψ := by
    refine hι.equalizer hΦ hΨ (funext fun y => ?_)
    obtain ⟨v, rfl⟩ :=
      (Global.RankinSelbergGlobal.ComplexStandardCompactBanach.compactFiniteEquiv (n := m + 1)
        ds.reverse).surjective y
    change Φ (compactSmoothInclusion ds.reverse v) = Ψ (compactSmoothInclusion ds.reverse v)
    set w := (longIntertwiningKFiniteEquiv hχ hn hexc hmn).symm v
    have hw : longIntertwiningKFinite hχ hn hexc w = v :=
      (longIntertwiningKFiniteEquiv hχ hn hexc hmn).apply_symm_apply v
    have h1 : eS.symm (T (compactSmoothInclusion ds.reverse v)) = ⟨w.val, w.2.1⟩ := by
      rw [hT]
      apply eS.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    have h2 : A ⟨w.val, w.2.1⟩ = ⟨v.val, v.2.1⟩ := by
      apply Subtype.ext
      change phaseIntegral (trivialPhase m) lebesgueHaar w.val = v.val
      rw [← coe_longIntertwiningKFinite hχ hn hexc w, hw]
    have h3 : eS'.symm (compactSmoothInclusion ds.reverse v) = ⟨v.val, v.2.1⟩ := by
      apply eS'.injective
      rw [LinearEquiv.apply_symm_apply]
      rfl
    change embed' (A (eS.symm (T _))) = embed' (eS'.symm _)
    rw [h1, h2, h3]
  let x := eS' ⟨h, hh⟩
  refine ⟨(eS.symm (T x)).val, (eS.symm (T x)).2, ?_⟩
  have hx : Φ x = Ψ x := congrFun hdense x
  have hA : A (eS.symm (T x)) = ⟨h, hh⟩ := by
    apply Global.RankinSelbergGlobal.ComplexStandardCompactBanach.embed_injective ds.reverse
    change Φ x = embed' ⟨h, hh⟩
    rw [hx]
    change embed' (eS'.symm (eS' ⟨h, hh⟩)) = _
    rw [LinearEquiv.symm_apply_apply]
  exact congrArg Subtype.val hA

include hχ in
/-- **Part (c), surjectivity.** For `m + 1 ≤ n`, every Haar measure `μ` on the upper unipotent
group (Borel structure) and every vector `h` of the principal series of the reversed characters,
some vector `f` of the exceptional principal series has long intertwining integral `h`. -/
theorem longIntertwining_surjective (hmn : m + 1 ≤ n)
    (hexc : IsKPComplexExceptional m n (fun i z => ((χ i z : ℂˣ) : ℂ))) :
    letI : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
    ∀ μ : Measure (GeneralLinear.upperUnipotent (m + 1) ℂ), μ.IsHaarMeasure →
      ∀ h ∈ principalSeries ℂ (m + 1) (fun i z => ((χ (m - i) z : ℂˣ) : ℂ)),
        ∃ f ∈ principalSeries ℂ (m + 1) (fun i z => ((χ i z : ℂˣ) : ℂ)),
          kpComplexLongIntertwiningIntegral μ f = h := by
  let : MeasurableSpace (GeneralLinear.upperUnipotent (m + 1) ℂ) := borel _
  intro μ hμ h hh
  have hn : 0 < n := by omega
  obtain ⟨c, hc, rfl⟩ := exists_eq_smul_entryHaar (m := m) lebesgueHaar μ hμ
  rw [principalSeries_reverse_eq_exceptionalData (hχ := hχ)] at hh
  obtain ⟨F, hF, hFh⟩ := exists_phaseIntegral_eq hχ hn hexc hmn hh
  have hc' : ((c : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr (NNReal.coe_ne_zero.mpr hc.ne')
  have hlin : phaseIntegral (trivialPhase m) lebesgueHaar (((c : ℝ) : ℂ)⁻¹ • F) =
      ((c : ℝ) : ℂ)⁻¹ • phaseIntegral (trivialPhase m) lebesgueHaar F := by
    funext g
    simp only [phaseIntegral, Pi.smul_apply, smul_eq_mul, mul_assoc, integral_const_mul]
  refine ⟨((c : ℝ) : ℂ)⁻¹ • F, ?_, ?_⟩
  · rw [principalSeries_eq_exceptionalData (hχ := hχ)]
    exact Submodule.smul_mem _ _ hF
  · rw [longIntertwining_smul_measure, longIntertwining_entryHaar_eq_phaseIntegral, hlin, hFh,
      smul_smul, mul_inv_cancel₀ hc', one_smul]

end Langlands.KazhdanPatterson.ComplexExceptional

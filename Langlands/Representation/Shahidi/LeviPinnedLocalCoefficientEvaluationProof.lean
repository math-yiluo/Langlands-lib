import Langlands.Representation.Shahidi.LeviJacquetStabilizationProof
import Langlands.Representation.Shahidi.LeviPinnedLocalCoefficientStatements
import Langlands.Representation.Shahidi.PinnedEvaluationWitnesses

/-! # The self-dual spherical evaluation of Shahidi's local coefficient -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open GeneralLinear HarmonicAnalysis MeasureTheory NormalizedIntertwining RankinSelberg
  RankinSelberg.HighlyRamified Unramified Whittaker

universe uF uV

section Witnesses

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := (T₀).topology
private local instance : ValuativeRel F.Carrier := (T₀).valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := (T₀).localField
private local instance : IsTopologicalRing F.Carrier := localCoefficientGammaTopologicalRing T₀
private local instance : T2Space F.Carrier := (T₀).fieldT2
private local instance : SecondCountableTopology F.Carrier := (T₀).secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩
private local instance (d : ℕ) : IsTopologicalGroup (GeneralLinear d F.Carrier) :=
  (T₀).generalLinearTopologicalGroup d

local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀
local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F
local notation "P" r:max => principalSeriesOfTuple F (fun _ : Fin (r + 1) => 1)

variable {m n : ℕ} (A : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (m + 1) F.Carrier))
  (B : SmoothRep.{0, uF, uV} ℂ (GeneralLinear (n + 1) F.Carrier))

local notation "π₁" => A.representation
local notation "π₂" => B.representation
local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hm hn
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ hm hn
local notation "μ" => OpenCell.matrixHaar F (n + 1) (m + 1)
local notation "μ'" => OpenCell.matrixHaar F (m + 1) (n + 1)
local notation "K₀" => maximalCompact T₀ (m + 1 + (n + 1))

set_option maxHeartbeats 1200000 in
private theorem analyticalExtension_stabilizes
    {V W : Type uV} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    (π : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V)
    (τ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) W)
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ m π) (h₂ : IsGeneric ψ n τ)
    (ℓ₁ : glFunctionals ψ m π) (ℓ₂ : glFunctionals ψ n τ)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) (s : ℂ)
    (J : glFunctionals ψ (m + 1 + n) ((T₀).shahidiSource hm hn s π τ))
    (hcell : let σ := (T₀).shahidiTwistedPair s π τ
      ∀ b : twoBlockCellSubmodule F m n (σ 0) (σ 1), J.val b.val =
        ∫ x, jacquetIntegrand m n ψ (pairFunctional ℓ₁.val ℓ₂.val)
          (twoBlockEval F m n (σ 0) (σ 1) b.val) x ∂μ) :
    (T₀).IsLeviSourceJacquetFunctional s π τ ψ ℓ₁.val ℓ₂.val μ J.val := by
  let σ₁ := twist ((T₀).determinantComplexPower (m + 1) (s / 2)) π
  let σ₂ := twist ((T₀).determinantComplexPower (n + 1) (-(s / 2))) τ
  let L₁ := twistFunctional _ _ _
    (determinantComplexPower_upperUnipotent F (m + 1) (s / 2)) π ℓ₁
  let L₂ := twistFunctional _ _ _
    (determinantComplexPower_upperUnipotent F (n + 1) (-(s / 2))) τ ℓ₂
  have hσ₁ : IsSmooth σ₁ := (isSmooth_twist_iff _ π
    ((T₀).isOpen_ker_determinantComplexPower (m + 1) (s / 2))).mpr h₁.2.1.1
  have hσ₂ : IsSmooth σ₂ := (isSmooth_twist_iff _ τ
    ((T₀).isOpen_ker_determinantComplexPower (n + 1) (-(s / 2)))).mpr h₂.2.1.1
  refine (twoBlockJacquetStabilizes_of_agreesWithCell F m n σ₁ σ₂ ψ ℓ₁.val ℓ₂.val
    hσ₁ hσ₂ L₁.property L₂.property hℓ₁ hℓ₂ μ J hcell ?_).2
  intro hJ₀ J'
  obtain ⟨a, ha⟩ := ((T₀).shahidiInducedWhittakerMultiplicityOne m n ψ hψ V W π τ h₁ h₂ s).1
    J.val J.property hJ₀ J'.val J'.property
  exact ⟨a, Subtype.ext ha⟩

set_option maxHeartbeats 1500000 in
private theorem exists_analyticStableSphericalJacquet
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (h₁ : IsGeneric ψ m π₁) (h₂ : IsGeneric ψ n π₂)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0)
    (f : ∀ s : ℂ, source s π₁ π₂) (v₁ : A) (v₂ : B)
    (hf₁ : ∀ s, eval s π₁ π₂ (f s) 1 = pairTensor v₁ v₂)
    (hf : ∀ s g k, k ∈ K₀ → eval s π₁ π₂ (f s) (g * k) = eval s π₁ π₂ (f s) g)
    (hflat : IsFlatShahidiSourceFamily m n π₁ π₂ f)
    (hv₁ : ∀ g, ℓ₁.val (π₁ g v₁) =
      Spherical.sphericalWhittaker ϖ₀ (standardCharacter ψ m) q₀ (fun _ => 1) g)
    (hv₂ : ∀ g, ℓ₂.val (π₂ g v₂) =
      Spherical.sphericalWhittaker ϖ₀ (standardCharacter ψ n) q₀ (fun _ => 1) g) :
    ∃ J : ∀ s, glFunctionals ψ (m + 1 + n) ((T₀).shahidiSource hm hn s π₁ π₂),
      (∀ s, (T₀).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁.val ℓ₂.val μ (J s).val) ∧
      ∀ s, (J s).val (f s) = (1 - spectralPoint q₀ (1 + s)) ^ ((m + 1) * (n + 1)) := by
  obtain ⟨J, hcell, han, _⟩ := balancedShahidiJacquetAnalytic.{uF, uV}
    p F m n A B ψ (isOfWhittakerType_of_isGeneric F h₁) (isOfWhittakerType_of_isGeneric F h₂)
    ℓ₁ ℓ₂ hℓ₁ hℓ₂ μ
  have hJ (s : ℂ) : (T₀).IsLeviSourceJacquetFunctional s π₁ π₂ ψ ℓ₁.val ℓ₂.val μ (J s).val :=
    analyticalExtension_stabilizes F π₁ π₂ ψ hψ h₁ h₂ ℓ₁ ℓ₂ hℓ₁ hℓ₂ s (J s) (hcell s)
  refine ⟨J, hJ, sphericalJacquet_eq_of_analytic_of_integrable F π₁ π₂ ψ hψ
    (fun s => (J s).val) f v₁ v₂ ℓ₁.val ℓ₂.val hf₁ hf hv₁ hv₂ (han f hflat) ?_⟩
  intro s j hi
  let Mat := Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier
  let : SigmaCompactSpace Mat := inferInstanceAs (SigmaCompactSpace (Fin (n + 1) → Fin (m + 1) → F.Carrier))
  exact actionStableIntegral_eq_integral (exists_compactOpen_radical_contains F) (hJ s (f s)) hi

set_option maxHeartbeats 1800000 in
private theorem pinnedLocalCoefficientFor
    (ψ : UnitaryAdditiveCharacter F.Carrier) (hψ : (T₀).additiveConductor ψ = 0)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ)
    (e₁ : (P m).Equiv π₁) (e₂ : (P n).Equiv π₂)
    (h₁ : IsGeneric ψ m π₁) (h₂ : IsGeneric ψ n π₂)
    (ℓ₁ : glFunctionals ψ m π₁) (ℓ₂ : glFunctionals ψ n π₂)
    (hℓ₁ : ℓ₁.val ≠ 0) (hℓ₂ : ℓ₂.val ≠ 0) :
    (T₀).IsLeviShahidiLocalCoefficientFor π₁ π₂ ψ μ μ μ' ℓ₁.val ℓ₂.val
      (trivialUnramifiedPairGamma F m n) := by
  obtain ⟨v₁, E₁, hk₁, hW₁, hline₁, htest₁⟩ := exists_pinnedSphericalTests F ψ hψ e₁ ℓ₁ hℓ₁
  obtain ⟨v₂, E₂, hk₂, hW₂, hline₂, htest₂⟩ := exists_pinnedSphericalTests F ψ hψ e₂ ℓ₂ hℓ₂
  obtain ⟨f, hf₁, hf, hflat⟩ := exists_flat_sphericalShahidiSource F π₁ π₂ v₁ v₂ hk₁ hk₂
  obtain ⟨g, hg₁, hg, hflat'⟩ := exists_flat_sphericalShahidiSource F π₂ π₁ v₂ v₁ hk₂ hk₁
  obtain ⟨J, hJ, hvalue⟩ := exists_analyticStableSphericalJacquet F A B ψ hψ h₁ h₂ ℓ₁ ℓ₂
    hℓ₁ hℓ₂ f v₁ v₂ hf₁ hf hflat hW₁ hW₂
  obtain ⟨Jrev, hJrev, hvalue'⟩ := exists_analyticStableSphericalJacquet F B A ψ hψ h₂ h₁ ℓ₂ ℓ₁
    hℓ₂ hℓ₁ g v₂ v₁ hg₁ hg hflat' hW₂ hW₁
  choose J' hJ' hmem _ using fun s => ((T₀).leviShahidiJacquetStabilization m n ψ hψ
    (OpenCell.haarK F) (OpenCell.haarK F) A B π₁ π₂
    h₁ h₂ ℓ₁.val ℓ₁.property ℓ₂.val ℓ₂.property hℓ₁ hℓ₂ s).2
  let JT (s : ℂ) : glFunctionals ψ (m + 1 + n) ((T₀).shahidiTarget hm hn s π₁ π₂) := ⟨J' s, hmem s⟩
  have hEq (s) (t : (T₀).ShahidiTargetSpace hm hn s π₁ π₂) :
      (JT s).val t = (Jrev (-s)).val ((T₀).shahidiTargetReversedSourceEquiv s π₁ π₂ t) := by
    have hrev := (T₀).isLeviTargetJacquetFunctional_of_reversedSource s π₁ π₂ ψ ℓ₁.val ℓ₂.val
      μ' (Jrev (-s)).val (hJrev (-s))
    exact HasActionStableIntegral.unique (leviJacquet_commonAdmissibleTruncations F (m + 1) (n + 1))
      (hJ' s t) (hrev t)
  obtain ⟨σ, hD⟩ := exists_trivialPrincipalSeries_fullDomain F ψ ν hψ A B e₁ e₂
  exact pinnedLocalCoefficientFor_of_spherical F π₁ π₂ ψ hψ h₁ h₂ σ hD ℓ₁.val ℓ₂.val
    E₁ E₂ v₁ v₂ hline₁ hline₂ htest₁ htest₂ f g hf₁ hg₁ hf hg J JT (fun s => (Jrev s).val)
    hJ hJ' hEq hvalue (fun s => by simpa only [Nat.mul_comm (n + 1) (m + 1)] using hvalue' s)

set_option maxHeartbeats 1300000 in
private theorem pinnedComparison_of_equiv
    (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (hψ : (T₀).additiveConductor ψ = 0)
    (e₁ : (P m).Equiv π₁) (e₂ : (P n).Equiv π₂)
    (h₁ : IsGeneric ψ m π₁) (h₂ : IsGeneric ψ n π₂) :
    IsLeviLocalCoefficientGammaComparison F ψ ν π₁ π₂ 1
      (rectangularMeasure ν.val (n + 1) (m + 1)) (rectangularMeasure ν.val (n + 1) (m + 1))
      (rectangularMeasure ν.val (m + 1) (n + 1)) := by
  refine ⟨trivialUnramifiedPairGamma F m n, trivialUnramifiedPairGamma F m n, ?_, ?_, by simp⟩
  · rw [selfDualRectangularMeasure_eq_matrixHaar F ψ ν hψ, selfDualRectangularMeasure_eq_matrixHaar F ψ ν hψ]
    refine ⟨?_, fun ℓ₁ hℓ₁ ℓ₂ hℓ₂ hℓ₁₀ hℓ₂₀ =>
      pinnedLocalCoefficientFor F A B ψ hψ ν e₁ e₂ h₁ h₂ ⟨ℓ₁, hℓ₁⟩ ⟨ℓ₂, hℓ₂⟩ hℓ₁₀ hℓ₂₀⟩
    obtain ⟨L₁, hL₁⟩ := h₁.2.2
    obtain ⟨L₂, hL₂⟩ := h₂.2.2
    exact ⟨L₁.val, L₁.property, L₂.val, L₂.property, hL₁, hL₂⟩
  · exact (IsPadicSymmetricGammaFactor.congr_equiv e₁ (smoothContragredientEquiv e₂).symm).mp
      (isPadicSymmetricGammaFactor_trivialUnramifiedSmoothDual F ψ ν hψ m n)

end Witnesses

set_option maxHeartbeats 1300000 in
/-- The constant-one unramified principal series give a self-dual evaluation
of the Levi-stabilized local coefficient at every pair of positive ranks. -/
theorem leviPinnedLocalCoefficientEvaluation :
    LeviPinnedLocalCoefficientEvaluationStatement.{uF, uV} := by
  intro p _ F ψ ν hψ m n
  let T := F.canonicalTopologicalData
  let := T.topology
  obtain ⟨A, ⟨e₁⟩⟩ := exists_trivialPrincipalSeries_equiv.{uF, uV} F ψ m
  obtain ⟨B, ⟨e₂⟩⟩ := exists_trivialPrincipalSeries_equiv.{uF, uV} F ψ n
  have h₁ := (isGeneric_iff_of_equiv ψ m e₁).mp
    (principalSeriesOfTuple_isGeneric F ψ (fun _ : Fin (m + 1) => 1) (by intro i; simp))
  have h₂ := (isGeneric_iff_of_equiv ψ n e₂).mp
    (principalSeriesOfTuple_isGeneric F ψ (fun _ : Fin (n + 1) => 1) (by intro i; simp))
  refine ⟨A, B, inferInstance, inferInstance, inferInstance, inferInstance, A.representation, B.representation,
    1, h₁, h₂, ?_,
    pinnedComparison_of_equiv F A B ψ ν hψ e₁ e₂ h₁ h₂⟩
  intro a w
  obtain ⟨v, rfl⟩ := e₂.toLinearEquiv.surjective w
  have h := e₂.toIntertwiningMap.isIntertwining _ _ (GeneralLinear.scalar a) v
  change e₂.toLinearEquiv ((principalSeriesOfTuple F (fun _ : Fin (n + 1) => 1))
    (GeneralLinear.scalar a) v) = B.representation (GeneralLinear.scalar a) (e₂.toLinearEquiv v) at h
  rw [trivialPrincipalSeries_centralCharacter F n a v, map_smul] at h
  exact h.symm

end Langlands.Shahidi

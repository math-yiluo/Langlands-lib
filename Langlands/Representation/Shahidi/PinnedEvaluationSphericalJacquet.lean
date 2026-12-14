import Langlands.Global.Factors.HeckeFiniteEpsilon
import Langlands.Representation.RankinSelberg.HighlyRamified.Duality
import Langlands.Representation.RankinSelberg.HighlyRamified.UnitarySpherical
import Langlands.Representation.Shahidi.BlockSwapSphericalIntegral
import Langlands.Representation.Shahidi.LocalCoefficientPadic
import Langlands.Representation.Shahidi.PinnedEvaluationSphericalSections
import Langlands.Representation.Shahidi.UnramifiedOpenCellSumProof

/-! # The Jacquet integral of the flat unramified section -/

noncomputable section

set_option autoImplicit false

namespace Langlands.Shahidi

open Conductor GeneralLinear GeneralLinear.Spherical HarmonicAnalysis MeasureTheory
  NormalizedIntertwining RankinSelberg RankinSelberg.HighlyRamified Unramified Whittaker

universe uF uV

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{uF} p)

local notation "T₀" => F.canonicalTopologicalData
private local instance : TopologicalSpace F.Carrier := F.canonicalTopologicalData.topology
private local instance : ValuativeRel F.Carrier := F.canonicalTopologicalData.valuativeRel
private local instance : IsNonarchimedeanLocalField F.Carrier := F.canonicalTopologicalData.localField
private local instance : T2Space F.Carrier := F.canonicalTopologicalData.fieldT2
private local instance : SecondCountableTopology F.Carrier := F.canonicalTopologicalData.secondCountableTopology
private local instance : MeasurableSpace F.Carrier := borel F.Carrier
private local instance : BorelSpace F.Carrier := ⟨rfl⟩

local notation "ϖ₀" => Unramified.uniformizerUnit_isUniformizingElement F
local notation "q₀" => PadicField.TopologicalData.residueCardinality T₀

/-- In conductor zero the self-dual field measure gives the integer ring volume one. -/
theorem selfDualHaar_eq_openCellHaar (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (hψ : (T₀).additiveConductor ψ = 0) :
    ν.val.measure = (OpenCell.haarK F).measure := by
  change ν.val.measure = Measure.addHaarMeasure (OpenCell.integersCompacts F)
  symm
  apply (Measure.addHaarMeasure_eq_iff _ _).mpr
  have hO : LocalFactor.PadicAbelian.integerRing T₀ =
      (OpenCell.integersCompacts F : Set F.Carrier) := Subtype.range_coe
  rw [← hO]
  exact Global.HeckeFunctionalEquation.selfDualHaar_integerRing_eq_one T₀ ψ ν hψ

/-- The rectangular product measures use the same conductor-zero normalization. -/
theorem selfDualRectangularMeasure_eq_matrixHaar (ψ : UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar T₀ ψ) (hψ : (T₀).additiveConductor ψ = 0) (a b : ℕ) :
    rectangularMeasure ν.val a b = OpenCell.matrixHaar F a b := by
  simp only [OpenCell.matrixHaar, rectangularMeasure, selfDualHaar_eq_openCellHaar F ψ ν hψ]
  rfl

set_option maxHeartbeats 1500000 in
/-- A nonzero standard Whittaker functional of a unitary unramified principal
series has a spherical vector whose coefficient is the normalized spherical
Whittaker function. -/
theorem exists_normalizedSphericalWhittakerVector (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hψ : (T₀).additiveConductor ψ = 0) {r : ℕ} (a : Fin (r + 1) → ℂˣ)
    (ha : ∀ i, ‖(a i : ℂ)‖ = 1)
    (ℓ : glFunctionals ψ r (principalSeriesOfTuple F a)) (hℓ : ℓ.val ≠ 0) :
    ∃ v, (∀ k ∈ maximalCompact T₀ (r + 1), principalSeriesOfTuple F a k v = v) ∧
      ∀ g, ℓ.val (principalSeriesOfTuple F a g v) =
        sphericalWhittaker ϖ₀ (standardCharacter ψ r) q₀ a g := by
  let π := principalSeriesOfTuple F a
  let : Representation.IsIrreducible π := (principalSeriesOfTuple_isGeneric F ψ a ha).1
  let ℓ' : glInverseFunctionals (ψ.scale (-1)) r π := ⟨ℓ.val, by
    simpa only [glInverseFunctionals, inverseStandardCharacter_scale_neg_one] using ℓ.property⟩
  have hψ' : Conductor.HasIntegerConductor (ψ.scale (-1)) :=
    hasIntegerConductor_of_additiveConductor_eq_zero F _
      ((additiveConductor_scale_neg_one F ψ).trans hψ)
  obtain ⟨w⟩ := principalSeriesOfTuple_nonempty_sphericalTest F _ hψ' a ha ℓ' hℓ
  obtain ⟨v, hv⟩ := modelMap_surjective π ℓ' w.val.val
  have hval (g : GeneralLinear (r + 1) F.Carrier) :
      ℓ.val (π g v) = sphericalTestFunction π ℓ' w g :=
    congrArg (fun u : (coefficientModel π ℓ').toSubmodule => u.val.val g) hv
  refine ⟨v, ?_, fun g => (hval g).trans ?_⟩
  · intro k hk
    change π k v = v
    apply (modelEquiv π ℓ' hℓ).toLinearEquiv.injective
    apply Subtype.ext
    apply Subtype.ext
    funext g
    change ℓ.val (π g (π k v)) = ℓ.val (π g v)
    rw [← Module.End.mul_apply, ← map_mul, hval, hval]
    have hk' : k ∈ Conductor.integralSubgroup (ValuativeRel.valuation F.Carrier).integer r := by
      rw [Conductor.mem_integralSubgroup]
      exact (GeneralLinearGroup.mem_integralSubgroup _ _ k).mp hk
    exact sphericalTestFunction_right_invariant π ℓ' w ⟨k, hk'⟩ g
  · have h := congrFun (principalSeriesOfTuple_sphericalTest_eq F _ hψ' a ha ℓ' hℓ w) g
    simpa only [inverseSphericalWhittaker_apply, inverseStandardCharacter_scale_neg_one] using h

section SphericalJacquet

variable {m n : ℕ} {V₁ V₂ : Type uV} [AddCommGroup V₁] [Module ℂ V₁]
  [AddCommGroup V₂] [Module ℂ V₂]
  (π₁ : Representation ℂ (GeneralLinear (m + 1) F.Carrier) V₁)
  (π₂ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V₂)

local notation "hm" => Nat.succ_pos m
local notation "hn" => Nat.succ_pos n
local notation "K₀" => maximalCompact T₀ (m + 1 + (n + 1))
local notation "source" => PadicField.TopologicalData.ShahidiSourceSpace T₀ hm hn
local notation "eval" => PadicField.TopologicalData.shahidiSourceEval T₀ hm hn
local notation "fieldFunction" => PadicField.TopologicalData.shahidiSourceFunction T₀ hm hn

set_option maxHeartbeats 1500000 in
/-- For trivial tuples the absolutely convergent Jacquet integral of the
spherical section is the product of the unramified Euler numerators. -/
theorem integral_sphericalShahidiSourceJacquet (ψ : UnitaryAdditiveCharacter F.Carrier)
    (hψ : (T₀).additiveConductor ψ = 0) :
    ∃ σ : ℝ, ∀ {s : ℂ}, σ < s.re →
    ∀ (f : source s π₁ π₂) (v₁ : V₁) (v₂ : V₂) (ℓ₁ : V₁ →ₗ[ℂ] ℂ) (ℓ₂ : V₂ →ₗ[ℂ] ℂ),
    eval s π₁ π₂ f 1 = pairTensor v₁ v₂ →
    (∀ g k, k ∈ K₀ → eval s π₁ π₂ f (g * k) = eval s π₁ π₂ f g) →
    (∀ g, ℓ₁ (π₁ g v₁) =
      sphericalWhittaker ϖ₀ (standardCharacter ψ m) q₀ (fun _ => 1) g) →
    (∀ g, ℓ₂ (π₂ g v₂) =
      sphericalWhittaker ϖ₀ (standardCharacter ψ n) q₀ (fun _ => 1) g) →
    let G := jacquetIntegrand m n ψ (pairFunctional ℓ₁ ℓ₂) (fieldFunction s π₁ π₂ f)
    Integrable G (OpenCell.matrixHaar F (n + 1) (m + 1)) ∧
      (∫ X, G X ∂OpenCell.matrixHaar F (n + 1) (m + 1)) =
        (1 - (q₀ : ℂ) ^ (-(1 + s))) ^ ((m + 1) * (n + 1)) := by
  obtain ⟨σ, hσ⟩ := unramifiedOpenCellSum.{uF} m n 0 0
  refine ⟨σ, ?_⟩
  intro s hs f v₁ v₂ ℓ₁ ℓ₂ hf hfix h₁ h₂
  let S := UnramifiedSection.sectionFunction (r := m) (t := n) ϖ₀ ψ (fun _ => 1) (fun _ => 1) s
  have hlaw := UnramifiedSection.sectionFunction_law (r := m) (t := n) ϖ₀
    (fun _ => 1) (fun _ => 1) s hψ
  have hsum := hσ p F ψ hψ _ ϖ₀ (fun _ => 1) (fun _ => 1)
    (by intro i; simp) (by intro j; simp) s hs S hlaw
  let G := jacquetIntegrand m n ψ (pairFunctional ℓ₁ ℓ₂) (fieldFunction s π₁ π₂ f)
  have hG (Y : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier) :
      G Y = S (blockWeyl (m + 1) (n + 1) F.Carrier *
        intertwiningUnipotent (m + 1) (n + 1) F.Carrier Y) *
        starRingEnd ℂ (ψ (Y (Fin.last n) 0) : ℂ) := by
    let g := blockWeyl (m + 1) (n + 1) F.Carrier *
      intertwiningUnipotent (m + 1) (n + 1) F.Carrier Y
    have hg₁ : (T₀).determinantNorm _ g = 1 :=
      OpenCell.determinantNorm_blockWeyl_mul_intertwiningUnipotent ϖ₀ Y
    obtain ⟨X, g₁, g₂, k, hk, hg⟩ :=
      OpenCell.exists_eq_upper_mul_blockSum_mul (r := m) (t := n) ϖ₀ g
    have hk' : k ∈ K₀ := by
      apply (GeneralLinearGroup.mem_integralSubgroup _ _ k).mpr
      exact (Conductor.mem_integralSubgroup _ _ k).mp hk
    rw [hg] at hg₁
    change intertwiningJacquetKernel m n ψ Y *
      pairFunctional ℓ₁ ℓ₂ (eval s π₁ π₂ f g) = _
    have hS := hlaw X g₁ g₂ k hk
    change S (upper (m + 1) (n + 1) F.Carrier X * blockSum (g₁, g₂) * k) = _ at hS
    rw [OpenCell.intertwiningJacquetKernel_eq_conj, show S _ = S g by rfl, hg,
      sphericalShahidiSource_apply_balanced F π₁ π₂ s f v₁ v₂ hf hfix X g₁ g₂ k hk' hg₁,
      hS, map_smul, pairFunctional_pairTensor, h₁, h₂]
    unfold UnramifiedSection.leviValue
    simp only [smul_eq_mul, mul_assoc]
    ac_rfl
  have hper : OpenCell.IsLatticePeriodic F G := by
    intro Y Z hZ
    have hZK : intertwiningUnipotent (m + 1) (n + 1) F.Carrier Z ∈ K₀ := by
      apply (GeneralLinearGroup.mem_integralSubgroup _ _ _).mpr
      refine (Conductor.mem_integralSubgroup _ (m + 1 + n) _).mp ?_
      exact intertwiningUnipotent_mem_maximalCompact Z
        ((OpenCell.mem_integralMatrices_iff F _ _ Z).mp hZ)
    dsimp only [G]
    simp only [jacquetIntegrand_apply, PadicField.TopologicalData.shahidiSourceFunction_apply,
      OpenCell.intertwiningJacquetKernel_add_integral ψ hψ Y Z hZ,
      intertwiningUnipotent_add, ← mul_assoc, hfix _ _ hZK]
  have hsum' : HasSum
      (fun Y : Matrix (Fin (n + 1)) (Fin (m + 1)) F.Carrier ⧸
          integralMatrices F (n + 1) (m + 1) => G (Quotient.out Y))
      ((1 - (q₀ : ℂ) ^ (-(1 + s))) ^ ((m + 1) * (n + 1))) := by
    simp only [hG, Units.val_one, inv_one, mul_one, one_mul, Finset.prod_const,
      Finset.card_univ, Fintype.card_fin, ← pow_mul, Nat.mul_comm] at hsum ⊢
    exact hsum
  obtain ⟨hi, hI⟩ := OpenCell.integrable_and_hasSum_of_isLatticePeriodic F hper
    hsum'.summable.norm
  exact ⟨hi, hI.unique hsum'⟩

end SphericalJacquet

end Langlands.Shahidi

import Langlands.BaseChange.CyclicInductionSphericalSlopeTraceStatement
import Langlands.BaseChange.CyclicSphericalCompactEvaluation
import Langlands.BaseChange.CyclicPartitionGermNormalization
import Langlands.BaseChange.CyclicInducedSlopeSliceTrace
import Langlands.BaseChange.AuxiliaryUnramifiedIntegers

/-! # Spherical compact slope traces for cyclic induction -/

noncomputable section
set_option autoImplicit false

namespace Langlands.BaseChange
namespace CyclicSpherical
open GeneralLinear Geometric MeasureTheory HarmonicAnalysis Hecke JacquetLanglands ValuativeRel
open RotationCosetTables MinimalRepresentativeTables BushnellKutzko TwistedVanDijk
open ParabolicConstantTerm

universe u v

attribute [local instance] LocalFieldTopology.t2Space LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

private theorem cutLeviTensor {N : ℕ} (B : BlockShape N) (c : Fˣ) (e : ℕ)
    (f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) F)) :
    SchwartzBruhat.cutoff (isClopen_compactSlopeLeviSet B c e) (SchwartzBruhat.piTensor f) =
      SchwartzBruhat.piTensor (fun i => compactSlopeCutoff (B.size i) c e (f i)) := by
  classical
  apply schwartzBruhat_ext
  intro x
  rw [SchwartzBruhat.cutoff_apply, SchwartzBruhat.piTensor_apply]
  by_cases hx : x ∈ compactSlopeLeviSet B c e
  · rw [Set.indicator_of_mem hx, SchwartzBruhat.piTensor_apply]
    exact Finset.prod_congr rfl fun i _ => by
      rw [compactSlopeCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_mem (hx i)]
  · rw [Set.indicator_of_notMem hx]
    have h : ¬ ∀ i, x i ∈ compactSlopeSet (B.size i) c e := hx
    obtain ⟨i, hi⟩ := not_forall.mp h
    symm
    apply Finset.prod_eq_zero (Finset.mem_univ i)
    rw [compactSlopeCutoff, SchwartzBruhat.cutoff_apply, Set.indicator_of_notMem hi]

section Induction

variable {m : ℕ} (B : BlockShape (m + 1))
  {V : Fin B.length → Type v} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))

attribute [local instance] glMeasurableSpace glBorelSpace

set_option hygiene false

local notation "T" => LocalFieldData.ofInstances F
local notation "K" => standardMaximalCompact F (m + 1)

open Classical in
set_option maxHeartbeats 1500000 in
set_option backward.isDefEq.respectTransparency false in
private theorem inducedSlopeFactors
    (μ : Measure (GeneralLinear (m + 1) F)) [μ.IsHaarMeasure]
    (hκK : ∀ k ∈ K, κ (determinant k) = 1) (hμ : μ (K : Set _) = 1)
    (c : Fˣ) (e : ℕ) (φ : SchwartzBruhat (GeneralLinear (m + 1) F)) :
    ∃ D : Distribution (B.Levi F),
      (∀ f : ∀ i, SchwartzBruhat (GeneralLinear (B.size i) F),
        D (SchwartzBruhat.piTensor f) = ∏ i, twistedDistribution (glHaar F (B.size i))
          (π i) (hπ i) (A i) (compactSlopeCutoff (B.size i) c e (f i))) ∧
      twistedDistribution μ ((T).normalizedProductInduced B π)
        (isAdmissible_normalizedProductInduced B π hπ) (inducedKappaIntertwiner B κ hκ π A hA)
        (compactSlopeCutoff (m + 1) c e φ) = D (normalizedParabolicConstantTerm F B φ) := by
  let μi (i : Fin B.length) := glHaar F (B.size i)
  have hμi (i : Fin B.length) : μi i (standardMaximalCompact F (B.size i)) = 1 :=
    glHaar_integralGL F (B.size i)
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F (m + 1)
  let Cut := SchwartzBruhat.cutoff (isClopen_compactSlopeLeviSet B c e)
  let D := twistedDistribution μM (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
    (leviTensorOperator B A)
  let Dcut : Distribution (B.Levi F) := D.comp Cut
  let φc := compactSlopeCutoff (m + 1) c e φ
  let ψ := kappaParabolicConstantTerm F B κ hκ φc
  have hψ : ψ = Cut (normalizedParabolicConstantTerm F B φ) := by
    have hct : kappaParabolicConstantTerm F B κ hκ φ =
        normalizedParabolicConstantTerm F B φ := by
      apply schwartzBruhat_ext
      intro x
      rw [kappaParabolicConstantTerm_apply, normalizedParabolicConstantTerm_apply]
      congr 1
      apply integral_congr_ae (Filter.Eventually.of_forall fun u => ?_)
      apply integral_congr_ae (Filter.Eventually.of_forall fun k => ?_)
      rw [hκK k.val k.property, Circle.coe_one, one_mul]
    apply schwartzBruhat_ext
    intro x
    change kappaParabolicConstantTerm F B κ hκ φc x = _
    rw [kappaParabolicConstantTerm_compactSlopeCutoff, hct]
  have hμM : μM = Measure.pi μi := by
    apply (Measure.haarMeasure_eq_iff (leviIntegralCompacts F B) _).mpr
    rw [coe_leviIntegralCompacts,
      show {x : B.Levi F | ∀ i, x i ∈ standardMaximalCompact F (B.size i)} =
        Set.univ.pi (fun i => (standardMaximalCompact F (B.size i) : Set _)) by simp [Set.pi],
      Measure.pi_pi]
    simp [hμi]
  refine ⟨Dcut, ?_, ?_⟩
  · intro g
    change D (Cut (SchwartzBruhat.piTensor g)) = _
    rw [cutLeviTensor]
    let f (i : Fin B.length) := compactSlopeCutoff (B.size i) c e (g i)
    have htensor (ν : Measure (B.Levi F)) [ν.IsHaarMeasure] (hν : ν = Measure.pi μi) :
        twistedDistribution ν (B.blockTensor π) (FiniteTensor.isAdmissible_external π hπ)
          (leviTensorOperator B A) (SchwartzBruhat.piTensor f) =
          ∏ i, twistedDistribution (μi i) (π i) (hπ i) (A i) (f i) := by
      subst ν
      exact twistedDistribution_external_piTensor μi π hπ A f
    exact htensor μM hμM
  · rw [KappaVanDijk.twistedDistribution_inducedKappaIntertwiner B hπ κ hκ A hA μ μM μU μK
      hμ (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) φc ψ
      (fun x => kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ μU
        (orbitalDescentRadicalHaar_integral B) μK φc x)]
    exact congrArg D hψ

end Induction
end CyclicSpherical

open GeneralLinear Geometric HarmonicAnalysis Hecke MeasureTheory ValuativeRel
open PadicField.TopologicalData Unramified BushnellKutzko BushnellKutzko.SplitTypeJacquet
open CyclicSteinbergRotationTrace RotationCosetTables TwistedVanDijk JacquetLanglands
open Conductor.UnramifiedPrincipalSeries (IsResidueCardinality)
open CyclicSpherical

universe u v

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

set_option allowUnsafeReducibility true in
attribute [local reducible] scaleShape

section Factors
variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)

set_option hygiene false
local notation "K" => F.Carrier
local notation "T" => F.canonicalTopologicalData
local notation "ϖ" => Units.mk0 (π : K) (coe_uniformizer_ne_zero hπ)

open Classical in
set_option backward.isDefEq.respectTransparency false in
set_option maxHeartbeats 1500000 in
private theorem partitionFactors [MeasurableSpace K] [BorelSpace K]
    {s m r e : ℕ} (hN : e * (r * s) = m + 1) (hr : 0 < r) (he : 0 < e)
    {π : 𝒪[K]} (hπ : Irreducible π) (κ : Kˣ →* Circle) (hκ : Continuous κ)
    (hker : ∀ a, κ a = 1 ↔ (r : ℤ) ∣ (T).ord (a : K))
    (μF : Measure K) [μF.IsAddHaarMeasure] (hμF : μF.real (𝒪[K] : Set K) = 1)
    (k : ℤ) (hk : IsCoprime k (e : ℤ)) (c : Kˣ) (φ : SphericalHeckeAlgebra F m)
    (t : s.Partition → ℂ) (ht : IsCyclicInductionSlopeTrace.{u,v} F hN hr he hπ κ k c φ t)
    (β : s.Partition) :
    HasCenteredFactors.{u,v} F (partitionBlockShape β) hr he hπ κ c φ (t β) := by
  obtain ⟨hP, D, hD, hpair, hval⟩ := ht
  let ζ := Circle.toUnits (κ ϖ)
  let b := partitionBlockShape β
  let B := scaleShape (scaleShape b r (r * s) rfl hr) e (m + 1) hN he
  have hord : FML.ord K (ϖ : K) = 1 := by
    change FML.ord K (π : K) = 1
    rw [FML.ord_of_ne_zero K (coe_uniformizer_ne_zero hπ)]
    exact_mod_cast ord_coe_of_irreducible F hπ
  have hϖ := PositiveSpherical.isUniformizingElement_of_ord_eq_one (π := ϖ) hord
  have hq : IsResidueCardinality (F := K) (Nat.card (T).ResidueField) := rfl
  let R := blockSteinbergProduct.{u, v} (r := r) F b he hr ζ
  obtain ⟨hR, A, hA, hfix, heq⟩ :=
    cyclicPartitionGermNormalization.{u,v} F hN hr he hπ hϖ hq κ hκ μF (sphericalHaar F m)
      hord hμF (spherical_mass F m) hker hP D hD k hk hpair β
  obtain ⟨P, hp, htrace⟩ := inducedSlopeFactors B R hR κ hκ A hA (sphericalHaar F m)
    (trivial_on_compact F κ hker) (spherical_mass F m) c e φ.val
  have hsize (i : Fin b.length) : B.size i = r * (e * b.size i) := Nat.mul_left_comm e r _
  refine ⟨B, rfl, hsize, P, fun i => twistedDistribution (glHaar K (B.size i))
    (R i) (hR i) (A i), fun i => ⟨hR i, A i, hA i, hfix i, rfl⟩, hp, ?_⟩
  refine (hval β).trans ?_
  rw [heq]
  exact htrace

end Factors

private theorem additiveMeasure {p : ℕ} [Fact p.Prime] (F : PadicField p)
    [MeasurableSpace F.Carrier] [BorelSpace F.Carrier] :
    ∃ (μ : Measure F.Carrier) (_ : μ.IsAddHaarMeasure),
      μ.real (𝒪[F.Carrier] : Set F.Carrier) = 1 := by
  let T := F.canonicalTopologicalData
  let : T2Space F.Carrier := T.fieldT2
  let S : TopologicalSpace.PositiveCompacts F.Carrier :=
    { carrier := 𝒪[F.Carrier]
      isCompact' := T.isCompact_integers
      interior_nonempty' := by
        rw [(Valuation.isOpen_integer (v := valuation F.Carrier)).interior_eq]
        exact ⟨0, Subring.zero_mem _⟩ }
  refine ⟨Measure.addHaarMeasure S, inferInstance, ?_⟩
  change ((Measure.addHaarMeasure S) (S : Set F.Carrier)).toReal = 1
  rw [Measure.addHaarMeasure_self, ENNReal.toReal_one]


set_option maxHeartbeats 1500000 in
theorem cyclicInductionSphericalSlopeTrace : CyclicInductionSphericalSlopeTraceStatement.{u,v} := by
  intro p hp F E _ _ _ σ r g h hr _ hσ heq _ κ hκ hk b hb φ e s he hF hE d hd c cE hc hcE
    π hπ πE hπE tF tE htF htE β
  let : MeasurableSpace F.Carrier := borel _
  let : BorelSpace F.Carrier := ⟨rfl⟩
  let : MeasurableSpace E.Carrier := borel _
  let : BorelSpace E.Carrier := ⟨rfl⟩
  obtain ⟨μF, hμF, hOF⟩ := additiveMeasure F
  obtain ⟨μE, hμE, hOE⟩ := additiveMeasure E
  have hdeg : Module.finrank F.Carrier E.Carrier = r := hσ.2.1
  have hq := F.canonicalTopologicalData.residueCardinality_eq_pow_finrank
    E.canonicalTopologicalData heq.symm
  rw [hdeg] at hq
  have hker := kappa_eq_one_iff_dvd_order F E κ heq.symm hk
  rw [hdeg] at hker
  have hcop := Int.isCoprime_iff_gcd_eq_one.mpr ((Int.gcd_comm d (e : ℤ)).trans hd)
  exact transferFactors F E hr hπ hπE κ hκ hker μF hOF μE hOE hq he (partitionBlockShape β)
    d c cE hc hcE hb φ
    (partitionFactors.{u,v} F hF hr he hπ κ hκ hker μF hOF d hcop c φ tF htF β)
    (partitionFactors.{v,v} E hE Nat.one_pos he hπE 1 continuous_const (fun _ => by simp)
      μE hOE d hcop cE (b φ) tE htE β)

end Langlands.BaseChange

import Langlands.BaseChange.CompactSlopeConstantTerm
import Langlands.BaseChange.DeterminantPreimageCharacterLocalIntegrabilityProof
import Langlands.BaseChange.ExternalTensorCharacterFunction
import Langlands.BaseChange.KappaCharacterCovariance
import Langlands.BaseChange.KappaTwistedCharacterLocalIntegrabilityReduction
import Langlands.BaseChange.KappaVanDijk
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.TwistedOrbitalFibreIntegration
import Langlands.Representation.Smooth.Schur.Proof

/-! # Slope support of induced determinant-twisted traces -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV

attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

private theorem dvd_rank_of_kappaIntertwiner
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) {κ : Fˣ →* Circle} {r : ℕ}
    (hker : ∀ z : Fˣ, κ z = 1 ↔ (r : ℤ) ∣ (LocalFieldData.ofInstances F).ord (z : F))
    {A : Module.End ℂ V} (hA : IsKappaIntertwiner κ π A) : r ∣ n := by
  let T := LocalFieldData.ofInstances F
  let z := scalarToCenter (n := n) T.uniformizerUnit
  obtain ⟨ω, ⟨_, hω⟩, _⟩ := admissibleSchur_centralCharacter π hπ hi
  obtain ⟨v, hv⟩ : ∃ v, A v ≠ 0 := by
    by_contra h
    push Not at h
    exact hA.1 (LinearMap.ext h)
  have he := LinearMap.congr_fun (hA.2 (z : GeneralLinear n F)) v
  change π (z : GeneralLinear n F) (A v) =
    (κ (determinant (z : GeneralLinear n F)) : ℂ) • A (π (z : GeneralLinear n F) v) at he
  rw [hω, hω, map_smul] at he
  have hχ : κ (determinant (z : GeneralLinear n F)) = 1 := by
    apply Circle.coe_eq_one.mp
    exact smul_left_injective ℂ (smul_ne_zero (ω z).ne_zero hv)
      (he.symm.trans (one_smul ℂ _).symm)
  have hdet : determinant (z : GeneralLinear n F) = T.uniformizerUnit ^ n := by
    change Matrix.GeneralLinearGroup.det (Matrix.GeneralLinearGroup.scalar (Fin n)
      T.uniformizerUnit) = T.uniformizerUnit ^ n
    rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin]
  have hdvd := (hker _).mp hχ
  change (r : ℤ) ∣ T.ord (determinant (z : GeneralLinear n F) : F) at hdvd
  rw [hdet, Units.val_pow_eq_pow_val, ← zpow_natCast, T.ord_zpow,
    T.uniformizerUnit_val, T.ord_uniformizer, mul_one] at hdvd
  exact Int.natCast_dvd_natCast.mp hdvd

private theorem ae_regularLeviBlock (B : BlockShape n) (i : Fin B.length)
    [MeasurableSpace (B.Levi F)] [BorelSpace (B.Levi F)]
    (ν : Measure (B.Levi F)) [ν.IsHaarMeasure] :
    ∀ᵐ x ∂ν, IsRegularSemisimple (x i) := by
  let _ : ∀ j : Fin B.length, MeasurableSpace (GeneralLinear (B.size j) F) := fun _ => borel _
  let _ : ∀ j : Fin B.length, BorelSpace (GeneralLinear (B.size j) F) := fun _ => ⟨rfl⟩
  let μ : ∀ j : Fin B.length, Measure (GeneralLinear (B.size j) F) := fun _ => Measure.haar
  obtain rfl : ‹MeasurableSpace (B.Levi F)› = MeasurableSpace.pi :=
    BorelSpace.measurable_eq.trans (@BorelSpace.measurable_eq _ _ MeasurableSpace.pi
      Pi.borelSpace).symm
  rw [Measure.isMulLeftInvariant_eq_smul ν (Measure.pi μ)]
  exact Measure.ae_smul_measure
    (Measure.tendsto_eval_ae_ae.eventually (ae_iff.mpr ((regularSemisimpleOpenConull F
      (B.size i)).2 (μ i)))) _

variable (B : BlockShape n)
  {V : Fin B.length → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
  (π : ∀ i, Representation ℂ (GeneralLinear (B.size i) F) (V i))
  (hπ : ∀ i, IsAdmissible (π i)) (κ : Fˣ →* Circle) (hκ : Continuous κ)
  (A : ∀ i, Module.End ℂ (V i)) (hA : ∀ i, IsKappaIntertwiner κ (π i) (A i))

/-- Over a characteristic-zero local field, the normalized induced twisted trace on
`compactSlopeCutoff n c b f` vanishes if `r * b` fails to divide some inducing block
size, where `r` is the order of the unramified twist. -/
def KappaCompactInducedTraceVanishingStatement : Prop :=
  ∀ [CharZero F], (∀ i, (π i).IsIrreducible) →
    ∀ (r : ℕ), 0 < r →
      (∀ z : Fˣ, κ z = 1 ↔ (r : ℤ) ∣ (LocalFieldData.ofInstances F).ord (z : F)) →
      ∀ (a : ℤ) (b : ℕ) (c : Fˣ), Int.gcd (b : ℤ) a = 1 →
        (LocalFieldData.ofInstances F).ord (c : F) = -a →
        (∃ i : Fin B.length, ¬ r * b ∣ B.size i) →
        letI : MeasurableSpace (GeneralLinear n F) := borel _
        haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
        ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure], μ (standardMaximalCompact F n) = 1 →
          ∀ f : SchwartzBruhat (GeneralLinear n F),
            twistedDistribution μ ((LocalFieldData.ofInstances F).normalizedProductInduced B π)
              (isAdmissible_normalizedProductInduced B π hπ)
              (inducedKappaIntertwiner B κ hκ π A hA) (compactSlopeCutoff n c b f) = 0

set_option maxHeartbeats 850000 in
theorem kappaCompactInducedTraceVanishing :
    KappaCompactInducedTraceVanishingStatement B π hπ κ hκ A hA := by
  classical
  intro _ hirr r hr hker a b c hab hc ⟨i, hi⟩
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  let _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let _ : MeasurableSpace (B.Levi F) := borel _
  let _ : BorelSpace (B.Levi F) := ⟨rfl⟩
  intro μG _ hμG f
  let μM := orbitalDescentLeviHaar F B
  let μU := orbitalDescentRadicalHaar (E := F) B
  let μK := standardCompactHaar F n
  let φ := compactSlopeCutoff n c b f
  let ψ := kappaParabolicConstantTerm F B κ hκ φ
  rw [kappaVanDijk F n B V π hπ κ hκ A hA μG μM μU μK hμG
    (orbitalDescentLeviHaar_integral F B) (orbitalDescentRadicalHaar_integral B) φ ψ
    (fun x => kappaParabolicConstantTerm_apply_unipotentSubgroup B κ hκ μU
      (orbitalDescentRadicalHaar_integral B) μK φ x)]
  have hdensity (j : Fin B.length) :=
    kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage.{u, uV}
      determinantPreimageCharacterLocalIntegrability.{u, uV} F (B.size j) κ
      (π j) (hπ j) (hirr j) (A j) (hA j)
  choose Θ hΘ hloc using hdensity
  have hproduct := isTwistedCharacterFunction_external π hπ A Θ hΘ
  change twistedDistribution μM (FiniteTensor.external π)
    (FiniteTensor.isAdmissible_external π hπ) (PiTensorProduct.map A) ψ = 0
  rw [(hproduct μM).2 ψ]
  have hsize := dvd_rank_of_kappaIntertwiner (π i) (hπ i) (hirr i) hker (hA i)
  have hzero : ∀ᵐ x ∂μM, ψ x * (∏ j, Θ j (x j)) = 0 := by
    filter_upwards [ae_regularLeviBlock B i μM] with x hxreg
    by_cases hx : x ∈ compactSlopeLeviSet B c b
    · have hnot : x i ∉ (kappaDeterminantCharacter κ (B.size i)).ker := by
        intro hxker
        have hχ : κ (determinant (x i)) = 1 := Circle.coe_eq_one.mp
          (congrArg (fun z : ℂˣ => (z : ℂ)) (MonoidHom.mem_ker.mp hxker))
        exact hi (mul_dvd_blockSize_of_mem_compactSlopeLeviSet B hr hab hc hx i
          hsize ((hker _).mp hχ))
      have hΘzero := ((hΘ i).hasTwistedCharacterValue (hloc i _ hxreg)).eq_zero_of_not_mem_ker
        ((hA i).2 (x i)) hnot
      rw [Finset.prod_eq_zero (Finset.mem_univ i) hΘzero, mul_zero]
    · change kappaParabolicConstantTerm F B κ hκ (compactSlopeCutoff n c b f) x * _ = 0
      rw [kappaParabolicConstantTerm_compactSlopeCutoff, SchwartzBruhat.cutoff_apply,
        Set.indicator_of_notMem hx, zero_mul]
  exact (integral_congr_ae hzero).trans (integral_zero _ _)

end Langlands.BaseChange

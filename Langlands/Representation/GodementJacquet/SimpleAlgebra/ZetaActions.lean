import Langlands.Representation.GodementJacquet.SimpleAlgebra.WeakZetaAction
import Langlands.Representation.GodementJacquet.SimpleAlgebra.ZetaConvolutionExchange
import Langlands.HarmonicAnalysis.PadicLatticeGeometryProof

/-! # The two zeta actions on a cuspidal representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.GodementJacquet.SimpleAlgebra

open MeasureTheory MeasureTheory.Measure Set Filter _root_.Topology
open Langlands.Automorphic.DivisionHeckeClass Langlands.HarmonicAnalysis Langlands.RankinSelberg

universe u

section Coefficients

variable {B : Type*} [Ring B]

/-- The extension of a unit-group function by zero to the algebra. -/
def extendUnitFunction (f : Bˣ → ℂ) (x : B) : ℂ := by
  classical
  exact if hx : IsUnit x then f hx.unit else 0

@[simp] theorem extendUnitFunction_unit (f : Bˣ → ℂ) (g : Bˣ) :
    extendUnitFunction f (g : B) = f g := by
  rw [extendUnitFunction, dite_eq_left g.isUnit]
  exact congrArg f (Units.ext g.isUnit.unit_spec)

theorem extendUnitFunction_nonunit (f : Bˣ → ℂ) {x : B} (hx : ¬ IsUnit x) :
    extendUnitFunction f x = 0 := by
  rw [extendUnitFunction, dite_eq_right hx]

variable {V : Type*} [TopologicalSpace B] [AddCommGroup V] [Module ℂ V]

/-- The elementary coefficient, extended by zero to the algebra. -/
def simpleCoefficient (ρ : Representation ℂ Bˣ V) (ℓ : SmoothDual ρ) (v : V) : B → ℂ :=
  extendUnitFunction (fun g => ℓ.val (ρ g v))

@[simp] theorem simpleCoefficient_unit (ρ : Representation ℂ Bˣ V)
    (ℓ : SmoothDual ρ) (v : V) (g : Bˣ) : simpleCoefficient ρ ℓ v (g : B) = ℓ.val (ρ g v) :=
  extendUnitFunction_unit _ g

theorem simpleCoefficient_mem (ρ : Representation ℂ Bˣ V) (hρ : IsSmooth ρ)
    (ℓ : SmoothDual ρ) (v : V) : simpleCoefficient ρ ℓ v ∈ simpleCoefficients ρ := by
  refine ⟨?_, fun _ hx => extendUnitFunction_nonunit _ hx⟩
  simp only [simpleCoefficient_unit]
  exact Submodule.subset_span ⟨ℓ, ⟨v, hρ v⟩, rfl⟩

end Coefficients

section Invariance

variable {B : Type*} [Ring B] [TopologicalSpace B] [IsTopologicalRing B]

/-- The units preserving an additive test under left multiplication form a subgroup. -/
def leftTestStabilizer (Φ : SchwartzBruhat B) : Subgroup Bˣ where
  carrier := {g | ∀ x : B, Φ ((g : B) * x) = Φ x}
  one_mem' := by simp
  mul_mem' := by
    intro a b ha hb x
    change Φ (((a * b : Bˣ) : B) * x) = Φ x
    rw [Units.val_mul, mul_assoc, ha, hb]
  inv_mem' := by
    intro a ha x
    have he := ha ((a⁻¹ : Bˣ).val * x)
    simpa only [← mul_assoc, Units.mul_inv, one_mul] using he.symm

/-- The left stabilizer of an additive Schwartz–Bruhat test is open in the unit group. -/
theorem isOpen_leftTestStabilizer (Φ : SchwartzBruhat B) :
    IsOpen (leftTestStabilizer Φ : Set Bˣ) := by
  apply (leftTestStabilizer Φ).isOpen_of_mem_nhds
  have h : ∀ᶠ g : Bˣ in 𝓝 1, ∀ x ∈ Function.support Φ, Φ ((g : B) * x) = Φ x := by
    apply (Hecke.TestFunction.isCompact_support Φ).eventually_forall_of_forall_eventually
    intro x _
    have he := (Φ.locallyConstant.comp_continuous
      ((Units.continuous_val.comp continuous_fst).mul continuous_snd)).eventually_eq (1, x)
    have hx := (Φ.locallyConstant.comp_continuous
      (continuous_snd : Continuous (Prod.snd : Bˣ × B → B))).eventually_eq (1, x)
    filter_upwards [he, hx] with p hp hp'
    change Φ ((p.1 : B) * p.2) = Φ (((1 : Bˣ) : B) * x) at hp
    simp only [Units.val_one, one_mul] at hp
    exact hp.trans hp'.symm
  have hi : ∀ᶠ g : Bˣ in 𝓝 1, ∀ x ∈ Function.support Φ,
      Φ ((g⁻¹ : Bˣ).val * x) = Φ x :=
    (continuous_inv.tendsto (1 : Bˣ)).eventually (by simpa only [inv_one] using h)
  filter_upwards [h, hi] with g hg hgi
  intro x
  by_cases hx : x ∈ Function.support Φ
  · exact hg x hx
  · by_cases hy : (g : B) * x ∈ Function.support Φ
    · simpa only [← mul_assoc, Units.inv_mul, one_mul] using (hgi _ hy).symm
    · simp only [Function.mem_support, not_not] at hx hy
      exact hy.trans hx.symm

end Invariance

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p} (T : F.TopologicalData)
  {B : Type u} [Ring B] [Algebra F.Carrier B] [FiniteDimensional F.Carrier B]
  [Algebra.IsCentral F.Carrier B] [IsSimpleRing B]
  [TopologicalSpace B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ]
  {n : ℕ}

/-- The open subgroup of units of reduced norm order zero. -/
def simpleNormKernel (hn : Module.finrank F.Carrier B = n ^ 2) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], OpenSubgroup Bˣ := by
  let := T.topology
  intro _
  let χ : Bˣ →* Multiplicative ℤ :=
    { toFun := fun g => Multiplicative.ofAdd (simpleNormOrder T n g)
      map_one' := simpleNormOrder_one T
      map_mul' := simpleNormOrder_mul T hn }
  exact ⟨χ.ker, (isOpen_discrete ({0} : Set ℤ)).preimage (continuous_simpleNormOrder T)⟩

omit [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
@[simp] theorem mem_simpleNormKernel (hn : Module.finrank F.Carrier B = n ^ 2) (g : Bˣ) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B], g ∈ simpleNormKernel T hn ↔ simpleNormOrder T n g = 0 := by
  let := T.topology
  intro _
  rfl

omit [Algebra.IsCentral F.Carrier B] [IsSimpleRing B] [MeasurableSpace B] [BorelSpace B]
  [MeasurableSpace Bˣ] [BorelSpace Bˣ] in
/-- Compact open subgroups of the unit group are cofinal among its open subgroups. -/
theorem simpleUnit_compactOpen_cofinal :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (K : OpenSubgroup Bˣ), ∃ L : OpenSubgroup Bˣ,
      IsCompact (L : Set Bˣ) ∧ L ≤ K := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _ K
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : TotallyDisconnectedSpace F.Carrier := (padicLatticeGeometry F T).1
  have : TotallyDisconnectedSpace B :=
    (finiteDimensionalCoordinates F.Carrier B).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : T2Space B := t2Space_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : T2Space Bˣ := hval.isEmbedding.t2Space
  have : TotallyDisconnectedSpace Bˣ := hval.isEmbedding.isTotallyDisconnected_range.mp
    (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  obtain ⟨L, hLK, hL, _⟩ := Hecke.TestFunction.commonCompactOpenBiInvariance Bˣ ∅ K
  exact ⟨L, hL, hLK⟩

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The actual zeta actions and their convolution relation at complementary parameters. -/
def HasZetaActionPair (n : ℕ) (μ : Measure B) (ρ : Representation ℂ Bˣ V)
    (s : ℂ) (Φhat : SchwartzBruhat B → B → ℂ)
    (P Q : SchwartzBruhat B → Module.End ℂ V) : Prop :=
  (∀ Φ : SchwartzBruhat B, HasWeakAction ρ (simpleUnitHaar T μ) (unitMellinTest T n Φ s) id (P Φ)) ∧
  (∀ Φ : SchwartzBruhat B, HasWeakAction ρ (simpleUnitHaar T μ)
    (unitMellinTest T n (Φhat Φ) (n - s)) Inv.inv (Q Φ)) ∧
  ∀ Φ Ψ, Q Φ * P Ψ = P Φ * Q Ψ

/-- Absolute Mellin convergence for ordinary and inverse cuspidal coefficients on the
common strip supplies the two endomorphism-valued zeta actions. -/
theorem exists_zetaActionPair (hn : Module.finrank F.Carrier B = n ^ 2)
    (ν : AdditiveHaarMeasure B) (ρ : Representation ℂ Bˣ V) (hρ : IsAdmissible ρ)
    (hi : ρ.IsIrreducible) (hc : IsAbsolutelyCuspidal F.Carrier ρ) (s : ℂ)
    (hconv : ∀ f ∈ simpleCoefficients ρ,
      UnitMellinConverges T (simpleUnitHaar T ν.measure) n (fun g => f (g : B)) s ∧
      UnitMellinConverges T (simpleUnitHaar T ν.measure) n (fun g : Bˣ => f (g⁻¹ : Bˣ).val) (n - s)) :
    letI := T.topology
    ∀ [IsModuleTopology F.Carrier B] (ψ : UnitaryAdditiveCharacter F.Carrier),
      ∃ P Q, HasZetaActionPair T n ν.measure ρ s
        (fun Φ => simpleFourier ψ n ν.measure Φ) P Q := by
  let := T.topology
  let := T.valuativeRel
  let := T.localField
  have := T.fieldT2
  intro _ ψ
  have := IsModuleTopology.isTopologicalRing F.Carrier B
  have : IsArtinianRing B := IsArtinianRing.of_finite F.Carrier B
  have : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier
  have : LocallyCompactSpace B := locallyCompactSpace_of_finiteDimensional F.Carrier B
  have : SecondCountableTopology B := secondCountableTopology_of_finiteDimensional F.Carrier B
  have hval := BaseChange.finiteAlgebra_isOpenEmbedding_unitsVal (F := F.Carrier) (A := B)
  have : LocallyCompactSpace Bˣ := hval.locallyCompactSpace
  have : SecondCountableTopology Bˣ := hval.isEmbedding.secondCountableTopology
  let η := simpleUnitHaar T ν.measure
  have : η.IsHaarMeasure := simpleUnitHaar_isHaarMeasure T ν.measure
  have : η.IsInvInvariant := simpleUnitHaar_isInvInvariant T ν.measure
  have hcofinal : ∀ K : OpenSubgroup Bˣ, ∃ L : OpenSubgroup Bˣ, IsCompact (L : Set Bˣ) ∧ L ≤ K :=
    fun K => simpleUnit_compactOpen_cofinal T K
  let M (Φ : SchwartzBruhat B) := unitMellinTest T n Φ s
  let Fhat (Φ : SchwartzBruhat B) := simpleFourier ψ n ν.measure Φ
  let N (Φ : SchwartzBruhat B) := unitMellinTest T n (Fhat Φ) (n - s)
  have hActs (Φ : SchwartzBruhat B) :
      ∃ P Q, HasWeakAction ρ η (M Φ) id P ∧ HasWeakAction ρ η (N Φ) Inv.inv Q := by
    let L : OpenSubgroup Bˣ := ⟨leftTestStabilizer Φ, isOpen_leftTestStabilizer Φ⟩
    let K := L ⊓ simpleNormKernel T hn
    have hw (g : Bˣ) (hg : g ∈ K) (z : ℂ) : simpleWeight T n g z = 1 := by
      simp [simpleWeight, (mem_simpleNormKernel T hn g).mp hg.2]
    have hM (k : Bˣ) (hk : k ∈ K) (g : Bˣ) : M Φ (k * g) = M Φ g := by
      have he : Φ ((k : B) * (g : B)) = Φ (g : B) := hk.1 _
      simp only [M, unitMellinTest, Units.val_mul, he, simpleWeight_mul T hn, hw k hk, one_mul]
    have hN (k : Bˣ) (hk : k ∈ K) (g : Bˣ) :
        (N Φ ∘ Inv.inv) (k * g) = (N Φ ∘ Inv.inv) g := by
      have he (x : B) : Φ ((k : B) * x) = Φ x := hk.1 x
      have hv : (simpleHaarDensity T k : ℂ) = 1 := by
        change (simpleNormModulus T k⁻¹ : ℂ) = 1
        rw [← simpleWeight_degree_eq_modulus T hn, hw _ (K.inv_mem hk)]
      have hF (x : B) : Fhat Φ (x * (k⁻¹ : Bˣ).val) = Fhat Φ x := by
        have hx := simpleFourier_leftTranslate T (n := n) ν k Φ x ψ
        simpa only [he, hv, one_mul, Fhat] using hx.symm
      simp only [Function.comp_apply, mul_inv_rev, N, unitMellinTest, Units.val_mul, hF,
        simpleWeight_mul T hn, hw _ (K.inv_mem hk), mul_one]
    let Φ' := simpleFourierSBOfDegree ψ (degree_pos hn) ν Φ
    have hmi (ℓ : SmoothDual ρ) (v : V) : Integrable (fun g => M Φ g * ℓ.val (ρ g v)) η := by
      simpa only [M, unitMellinTest, simpleCoefficient_unit, mul_assoc,
        mul_comm (simpleWeight T n _ s)] using
        (hconv _ (simpleCoefficient_mem ρ hρ.1 ℓ v)).1 Φ
    have hni (ℓ : SmoothDual ρ) (v : V) :
        Integrable (fun g => N Φ g * ℓ.val (ρ g⁻¹ v)) η := by
      have hn' := (hconv _ (simpleCoefficient_mem ρ hρ.1 ℓ v)).2 Φ'
      simp only [Φ', simpleFourierSBOfDegree_apply, simpleCoefficient_unit] at hn'
      simpa only [N, Fhat, unitMellinTest, mul_assoc, mul_comm (simpleWeight T n _ _)] using hn'
    obtain ⟨P, hP⟩ := exists_weakAction ρ hρ hcofinal η (M Φ) hmi K hM
    obtain ⟨Q, hQ⟩ := exists_weakAction ρ hρ hcofinal η (N Φ ∘ Inv.inv) (fun ℓ v => by
      have h := (measurePreserving_inv η).integrable_comp_of_integrable (hni ℓ v)
      simpa only [Function.comp_def, inv_inv] using h) K hN
    refine ⟨P, Q, hP, fun ℓ v => (hQ ℓ v).trans ?_⟩
    have h := (measurePreserving_inv η).integral_comp
      (MeasurableEquiv.inv Bˣ).measurableEmbedding (fun g => N Φ g * ℓ.val (ρ g⁻¹ v))
    simpa only [Function.comp_apply, inv_inv, id_eq] using h
  choose P Q hP hQ using hActs
  refine ⟨P, Q, hP, hQ, fun Φ Ψ => ?_⟩
  apply LinearMap.ext
  intro v
  apply eq_of_smoothDual_eval_eq ρ hρ.1 hcofinal
  intro ℓ
  let f := simpleCoefficient ρ ℓ v
  have hf : f ∈ simpleCoefficients ρ := simpleCoefficient_mem ρ hρ.1 ℓ v
  obtain ⟨ω, hω⟩ := exists_simpleCoefficient_scalarCharacter F.Carrier ρ hρ hi
  obtain ⟨C, hC, hCs⟩ := exists_compact_scalarSupport T ρ hc hf ω (hω _ hf)
  have hfc := continuous_of_mem_biSmoothMatrixCoefficients ρ _ hf.1
  obtain ⟨hI₁, hI₂, hEq⟩ := integral_unitMellin_convolution_exchange T hn ν Φ Ψ
    (fun g : Bˣ => f (g : B)) hfc s (hconv f hf).1 (hconv f hf).2 C hC hCs ψ
  have h₁ := HasWeakAction.comp_apply ρ η (M Φ) (N Ψ) id Inv.inv (hP Φ) (hQ Ψ) ℓ v (by
    simpa only [f, simpleCoefficient_unit, id_eq] using hI₁)
  have h₂ := HasWeakAction.comp_apply ρ η (N Φ) (M Ψ) Inv.inv id (hQ Φ) (hP Ψ) ℓ v (by
    simpa only [f, simpleCoefficient_unit, id_eq] using hI₂)
  rw [Module.End.mul_apply, Module.End.mul_apply, h₂, h₁]
  simpa only [f, simpleCoefficient_unit, id_eq, M, N, Fhat] using hEq.symm

end Langlands.GodementJacquet.SimpleAlgebra

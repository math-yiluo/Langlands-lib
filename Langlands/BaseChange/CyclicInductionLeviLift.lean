import Langlands.BaseChange.CyclicInductionLeviLiftStatement
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.CyclicInductionRegularMeasures
import Langlands.BaseChange.CyclicInductionCharpoly
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TraceDistributionHaarScaling
import Langlands.BaseChange.RegularSemisimpleOrbit
import Langlands.BaseChange.RegularOrbitParameters
import Langlands.BaseChange.TwistedCharacter.GeneralLinearUnimodular
import Langlands.Representation.Parabolic.FlattenedRefinementModulusCalculation
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition
import Langlands.TraceFormula.PiOrbitalProductFormula

/-!
# Proof: `κ`-lifts on a block Levi subgroup

`cyclicInductionLeviLift` proves `CyclicInductionLeviLiftStatement`: if for each block `a` of a
block shape `B` of `m` the representation `π_a` of `GL_{m_a d}(F)` is a `κ`-lift of the
representation `τ_a` of `GL_{m_a}(E)` (`IsKappaLift`), then on the block Levi subgroups
`M_G = ∏_a GL_{m_a d}(F)` and `M_H = ∏_a GL_{m_a}(E)` the twisted trace of `⊗_a π_a` with the
operator `⊗_a A_a` equals `∏_a c_a` times the character of `⊗_a τ_a` on matching test functions.
No irreducibility is assumed.

The proof is multilinear algebra over the block `κ`-lifts.

* The Borel Haar measures on the Levi subgroups are `μG = α ∏_a μG_a` and `μH = β ∏_a μH_a`
  for Haar measures `μG_a`, `μH_a` on the blocks and constants `α, β > 0`.
* The test function `ψ` on `M_G` is a finite combination of pure tensors whose factors are
  supported in the regular semisimple sets of the blocks
  (`SchwartzBruhat.exists_piTensor_decomposition_of_support`). The regular transfer
  `cyclicInductionRegularTransfer` gives each factor a matching function on the block of `M_H`,
  and the block `κ`-lifts with `twistedDistribution_external_piTensor` give
  `tr((⊗_a π_a)(ψ) ∘ (⊗_a A_a)) = (∏_a c_a) tr (⊗_a τ_a)(g'')` for the product measures and the
  resulting combination `g''` of pure tensors on `M_H`.
* The `κ`-orbital integrals on `M_G` of combinations of pure tensors are combinations of products
  of block `κ`-orbital integrals (`leviKappaOrbitalIntegral_sum`), and the ordinary orbital
  integrals on `M_H` of pure tensors are products of block orbital integrals
  (`orbitalIntegral_piTensor`). Hence `h = β g - α g''` has vanishing orbital integrals at the
  elements with regular semisimple restricted blocks, for quotient measures built from block data.
* A block `κ`-lift applied to the zero test function on `GL_{m_a d}(F)` shows that the character
  of `τ_a` vanishes on regularly supported functions with vanishing orbital integrals
  (`IsKappaLift.distribution_eq_zero`). Replacing the orbital-integral functionals by the
  characters one block at a time (`distribution_pi_eq_zero_of_orbitalIntegral_eq_zero`) gives
  that the character of `⊗_a τ_a` vanishes on `h`, which is the statement.
-/

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands GeneralLinear
open Langlands.QuotientIntegration Langlands.TraceFormula
open scoped NNReal

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.t2Space
  LocalFieldTopology.generalLinear_t2Space LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_sigmaCompactSpace
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u v uV uW

section RegularOrbit

variable {K : Type u} [Field K] [TopologicalSpace K] [IsTopologicalRing K] [T2Space K] {n : ℕ}
  [LocallyCompactSpace (GeneralLinear n K)] [SigmaCompactSpace (GeneralLinear n K)]

/-- At a regular semisimple element, the orbit function of a Schwartz–Bruhat function is
integrable for every quotient measure finite on compact sets. -/
theorem integrable_orbitFunction_of_isRegularSemisimple (γ : GeneralLinear n K)
    (hγ : IsRegularSemisimple γ) (ν : Measure (LeftQuotient (glCentralizer γ)))
    [IsFiniteMeasureOnCompacts ν] (f : SchwartzBruhat (GeneralLinear n K)) :
    Integrable (twistedOrbitFunction (MonoidHom.id (GeneralLinear n K)) γ f) ν := by
  have hco := hasCompactSupport_regularSemisimpleOrbitFunction γ hγ f.hasCompactSupport
  have hc : Continuous
      (twistedOrbitFunction (MonoidHom.id (GeneralLinear n K)) γ (f : GeneralLinear n K → ℂ)) := by
    rw [regularSemisimpleOrbitFunction_eq_comp γ hγ]
    exact f.continuous.comp (continuous_subtype_val.comp
      (regularSemisimpleOrbitHomeomorph γ hγ).continuous)
  exact hc.integrable_of_hasCompactSupport hco

/-- At a regular semisimple element, the orbit function of a Schwartz–Bruhat function weighted
by a continuous character is integrable for every quotient measure finite on compact sets. -/
theorem integrable_weightedOrbitFunction_of_isRegularSemisimple
    (ω : GeneralLinear n K →* Circle) (hω : Continuous ω) (γ : GeneralLinear n K)
    (hγ : IsRegularSemisimple γ) (h : ∀ c ∈ glCentralizer γ, ω c = 1)
    (ν : Measure (LeftQuotient (glCentralizer γ))) [IsFiniteMeasureOnCompacts ν]
    (f : SchwartzBruhat (GeneralLinear n K)) :
    Integrable (weightedOrbitFunction ω γ h f) ν := by
  refine (integrable_orbitFunction_of_isRegularSemisimple γ hγ ν f).mono ?_
    (ae_of_all _ fun q => ?_)
  · have hc : Continuous (weightedOrbitFunction ω γ h f) :=
      continuous_quot_lift _ ((continuous_subtype_val.comp hω).mul
        (f.continuous.comp ((continuous_inv.mul continuous_const).mul continuous_id)))
    exact hc.aestronglyMeasurable
  · induction q using Quotient.inductionOn with
    | h x =>
      change ‖(ω x : ℂ) * f (x⁻¹ * γ * x)‖ ≤ ‖f (x⁻¹ * γ * x)‖
      rw [norm_mul, Circle.norm_coe, one_mul]

end RegularOrbit

section KappaOrbital

variable {F : Type u} [Field F] [TopologicalSpace F] {n : ℕ}

/-- The `κ`-orbital integral of a function vanishing everywhere is zero. -/
theorem kappaOrbitalIntegral_eq_zero_of_forall (κ : Fˣ →* Circle) (z : GeneralLinear n F)
    (ν : Measure (LeftQuotient (glCentralizer z))) (φ : GeneralLinear n F → ℂ)
    (hφ : ∀ x, φ x = 0) : kappaOrbitalIntegral κ z ν φ = 0 := by
  unfold kappaOrbitalIntegral
  by_cases h : ∀ c ∈ glCentralizer z, (κ.comp determinant) c = 1
  · rw [dite_eq_left h]
    have h0 : weightedOrbitFunction (κ.comp determinant) z h φ = fun _ => 0 := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => exact (congrArg _ (hφ _)).trans (mul_zero _)
    rw [weightedOrbitalIntegral, h0, integral_zero]
  · rw [dite_eq_right h]

end KappaOrbital

section Block

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
  {d m : ℕ}
variable [T2Space (GeneralLinear m E)] [LocallyCompactSpace (GeneralLinear m E)]
  [TotallyDisconnectedSpace (GeneralLinear m E)]
variable {V : Type uV} [AddCommGroup V] [Module ℂ V] {W : Type uW} [AddCommGroup W] [Module ℂ W]
variable {b : Module.Basis (Fin d) F E} {κ : Fˣ →* Circle} {σ₀ : E ≃ₐ[F] E} {e₀ : E}
  {τ : Representation ℂ (GeneralLinear m E) W} {hτ : IsAdmissible τ}
  {π : Representation ℂ (GeneralLinear (m * d) F) V} {hπ : IsAdmissible π}
  {A : Module.End ℂ V} {c : ℂ}

/-- The trace identity of a `κ`-lift, for arbitrary Borel measurable structures. -/
theorem IsKappaLift.trace_eq (h : IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c)
    [mG : MeasurableSpace (GeneralLinear (m * d) F)] [hG : BorelSpace (GeneralLinear (m * d) F)]
    [mH : MeasurableSpace (GeneralLinear m E)] [hH : BorelSpace (GeneralLinear m E)]
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (f : SchwartzBruhat (GeneralLinear m E))
    (hφ : IsRegularSupported φ)
    (hf : ∀ y : GeneralLinear m E, f y ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m y))
    (hmatch : AreKappaMatching b κ σ₀ e₀ μG μH φ f) :
    twistedDistribution μG π hπ A φ = c * Character.distribution μH τ hτ f := by
  obtain rfl : mG = borel _ := hG.measurable_eq
  obtain rfl : mH = borel _ := hH.measurable_eq
  exact h.2.2 μG μH φ f hφ hf hmatch

/-- If `π` is a `κ`-lift of `τ`, the character of `τ` vanishes on every test function supported
in the elements with regular semisimple restriction whose orbital integrals at all such elements
vanish: such a function matches the zero function. -/
theorem IsKappaLift.distribution_eq_zero (h : IsKappaLift b κ σ₀ e₀ τ hτ π hπ A c)
    [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
    [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]
    (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
    (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
    (f : SchwartzBruhat (GeneralLinear m E))
    (hf : ∀ y : GeneralLinear m E, f y ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m y))
    (hO : ∀ γ : GeneralLinear m E, IsRegularSemisimple (restrictionEmbedding b m γ) →
      ∀ (τγ : Measure (glCentralizer γ)) [τγ.IsHaarMeasure] [τγ.IsMulRightInvariant]
        (νγ : Measure (LeftQuotient (glCentralizer γ))),
        IsCompatible (glCentralizer γ) μH τγ νγ → orbitalIntegral γ νγ f = 0) :
    Character.distribution μH τ hτ f = 0 := by
  have hmatch : AreKappaMatching b κ σ₀ e₀ μG μH
      (⇑(0 : SchwartzBruhat (GeneralLinear (m * d) F))) f := by
    intro γ hγ τH _ _ τG _ _ νH νG hH _ _
    rw [hO γ hγ τH νH hH, kappaOrbitalIntegral_eq_zero_of_forall κ _ νG
      (⇑(0 : SchwartzBruhat (GeneralLinear (m * d) F))) fun _ => rfl, mul_zero]
  have h0 := h.trace_eq μG μH 0 f (fun _ hx => absurd rfl hx) hf hmatch
  rw [map_zero] at h0
  exact (mul_eq_zero.mp h0.symm).resolve_left h.1

end Block

section BlockMeasures

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E] {d m : ℕ}
  (b : Module.Basis (Fin d) F E)

/-- The elements whose restriction is regular semisimple form an open set. -/
theorem isOpen_setOf_restriction_isRegularSemisimple [CharZero F] :
    IsOpen {γ : GeneralLinear m E | IsRegularSemisimple (restrictionEmbedding b m γ)} :=
  (isOpen_regularSemisimple (m * d)).preimage (isClosedEmbedding_restrictionEmbedding b).continuous

variable [MeasurableSpace (GeneralLinear (m * d) F)] [BorelSpace (GeneralLinear (m * d) F)]
  [MeasurableSpace (GeneralLinear m E)] [BorelSpace (GeneralLinear m E)]

/-- When the restriction `restrictionEmbedding b m γ` is regular semisimple, transporting a right
Haar measure `τ` on the centralizer of `γ` along `restrictionCentralizerEquiv` gives a right Haar
measure `τG` on the centralizer of the restriction, and the two images in `GL_{md}(F)` agree: the
image of `τ` under `restrictionEmbedding` is the image of `τG` under the inclusion. -/
theorem exists_restrictionCentralizer_measure (γ : GeneralLinear m E)
    (hγ : IsRegularSemisimple (restrictionEmbedding b m γ))
    (τ : Measure (glCentralizer γ)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant] :
    ∃ τG : Measure (glCentralizer (restrictionEmbedding b m γ)), τG.IsHaarMeasure ∧
      τG.IsMulRightInvariant ∧
      Measure.map (fun t : glCentralizer γ => restrictionEmbedding b m (t : GeneralLinear m E)) τ =
        Measure.map (fun t : glCentralizer (restrictionEmbedding b m γ) =>
          (t : GeneralLinear (m * d) F)) τG := by
  let e := restrictionCentralizerEquiv b γ hγ
  have hcH := isClosed_twistedCentralizer (MonoidHom.id (GeneralLinear m E)) continuous_id γ
  let : LocallyCompactSpace (glCentralizer γ) := hcH.locallyCompactSpace
  let : SecondCountableTopology (glCentralizer γ) :=
    Topology.IsEmbedding.subtypeVal.secondCountableTopology
  have : (τ.map e).IsHaarMeasure := e.isHaarMeasure_map τ
  refine ⟨τ.map e, inferInstance,
    isMulRightInvariant_of_continuousMulEquiv e.symm τ (τ.map e), ?_⟩
  have hem : Measurable (e : glCentralizer γ → glCentralizer (restrictionEmbedding b m γ)) :=
    (map_continuous e).measurable
  rw [Measure.map_map (g := fun t : glCentralizer (restrictionEmbedding b m γ) =>
    (t : GeneralLinear (m * d) F)) measurable_subtype_coe hem]
  rfl

end BlockMeasures

/-- For a finite combination of tensors, replace the testing functionals by the detected
functionals one coordinate at a time. -/
private theorem sum_prod_zero_of_factor_detection
    {ι τ : Type*} [Fintype ι] {V : ι → Type*} [∀ i, AddCommMonoid (V i)]
    [∀ i, Module ℂ (V i)]
    (s : Finset τ) (c : τ → ℂ) (f : τ → ∀ i, V i)
    (T : ∀ i, Set (V i →ₗ[ℂ] ℂ)) (O : ∀ i, V i →ₗ[ℂ] ℂ)
    (hT : ∀ (t : ∀ i, V i →ₗ[ℂ] ℂ), (∀ i, t i ∈ T i) →
      ∑ j ∈ s, c j * ∏ i, t i (f j i) = 0)
    (hO : ∀ i (v : V i), (∀ t ∈ T i, t v = 0) → O i v = 0) :
    ∑ j ∈ s, c j * ∏ i, O i (f j i) = 0 := by
  classical
  have hmix (J : Finset ι) :
      ∀ (t : ∀ i, V i →ₗ[ℂ] ℂ), (∀ i ∈ J, t i = O i) →
        (∀ i ∉ J, t i ∈ T i) → ∑ j ∈ s, c j * ∏ i, t i (f j i) = 0 := by
    induction J using Finset.induction_on with
    | empty =>
      intro t _ ht
      exact hT t fun i => ht i (Finset.notMem_empty i)
    | @insert i J hi ih =>
      intro t hJ ht
      let v : V i := ∑ j ∈ s, (c j * ∏ k ∈ Finset.univ.erase i, t k (f j k)) • f j i
      have heval (a : V i →ₗ[ℂ] ℂ) :
          a v = ∑ j ∈ s, c j * ∏ k, Function.update t i a k (f j k) := by
        rw [map_sum]
        refine Finset.sum_congr rfl fun j _ => ?_
        rw [map_smul, smul_eq_mul, mul_assoc,
          ← Finset.prod_erase_mul _ _ (Finset.mem_univ i), Function.update_self]
        congr 2
        exact Finset.prod_congr rfl fun k hk => by
          rw [Function.update_of_ne (Finset.mem_erase.mp hk).1]
      have hz (a : V i →ₗ[ℂ] ℂ) (ha : a ∈ T i) : a v = 0 := by
        rw [heval]
        apply ih
        · intro k hk
          rw [Function.update_of_ne (ne_of_mem_of_not_mem hk hi)]
          exact hJ k (Finset.mem_insert_of_mem hk)
        · intro k hk
          by_cases hki : k = i
          · subst k
            simpa only [Function.update_self] using ha
          · rw [Function.update_of_ne hki]
            exact ht k (by simpa only [Finset.mem_insert, not_or, hki, false_or] using hk)
      have hvi := hO i v hz
      rw [← hJ i (Finset.mem_insert_self i J), heval, Function.update_eq_self] at hvi
      exact hvi
  exact hmix Finset.univ O (fun _ _ => rfl) (fun i hi => (hi (Finset.mem_univ i)).elim)

section Levi

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (κ : Fˣ →* Circle) (B : BlockShape n)

/-- `κ ∘ det` on a block Levi subgroup is the product of `κ ∘ det` on the blocks. -/
theorem leviKappaCharacter_apply (x : B.Levi F) :
    leviKappaCharacter κ B x = ∏ a, (κ.comp determinant) (x a) := by
  change κ (determinant (B.leviEmbedding F x)) = _
  rw [Parabolic.FlattenedModulusCalculation.determinant_leviEmbedding, map_prod]
  rfl

/-- `κ ∘ det` on a block Levi subgroup, as a complex number, is the product of the complex values
of `κ ∘ det` on the blocks. -/
theorem leviKappaCharacter_coe (x : B.Levi F) :
    (leviKappaCharacter κ B x : ℂ) = ∏ a, ((κ.comp determinant) (x a) : ℂ) := by
  rw [leviKappaCharacter_apply]
  exact map_prod Circle.coeHom _ _

/-- `κ ∘ det` is trivial on the centralizer of `x` in a block Levi subgroup if and only if it is
trivial on the centralizer of every block of `x`. -/
theorem leviKappaCharacter_trivial_iff (x : B.Levi F) :
    (∀ c ∈ twistedCentralizer (MonoidHom.id (B.Levi F)) x, leviKappaCharacter κ B c = 1) ↔
      ∀ a, ∀ c ∈ glCentralizer (x a), (κ.comp determinant) c = 1 := by
  classical
  constructor
  · intro h a c hc
    have hmem : (Pi.mulSingle a c : B.Levi F) ∈ twistedCentralizer (MonoidHom.id (B.Levi F)) x := by
      refine (mem_twistedCentralizer_pi x _).mpr fun a' => ?_
      by_cases ha' : a' = a
      · subst ha'
        rw [Pi.mulSingle_eq_same]
        exact hc
      · rw [Pi.mulSingle_eq_of_ne ha']
        exact one_mem _
    have h1 := h _ hmem
    rw [leviKappaCharacter_apply, Finset.prod_eq_single a] at h1
    · simpa only [Pi.mulSingle_eq_same] using h1
    · intro a' _ ha'
      rw [Pi.mulSingle_eq_of_ne ha', map_one]
    · intro ha
      exact absurd (Finset.mem_univ a) ha
  · intro h c hc
    have hc' := (mem_twistedCentralizer_pi x c).mp hc
    rw [leviKappaCharacter_apply]
    exact Finset.prod_eq_one fun a _ => h a (c a) (hc' a)

/-- Rescaling the quotient measure rescales the `κ`-orbital integral of a block Levi
subgroup. -/
theorem leviKappaOrbitalIntegral_smul_measure (x : B.Levi F)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi F)) x))) (r : ℝ≥0)
    (ψ : B.Levi F → ℂ) :
    leviKappaOrbitalIntegral κ B x (r • ν) ψ = (r : ℝ) • leviKappaOrbitalIntegral κ B x ν ψ := by
  unfold leviKappaOrbitalIntegral
  split
  · exact integral_smul_nnreal_measure ..
  · simp

/-- The `κ`-orbital integral on a block Levi subgroup of a finite combination of pure tensors, at
an element with regular semisimple blocks, for a quotient measure carried to a product of block
quotient measures. -/
theorem leviKappaOrbitalIntegral_sum (hκ : Continuous κ) (x : B.Levi F)
    (hx : ∀ a, IsRegularSemisimple (x a))
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi F)) x)))
    (ν' : ∀ a, Measure (LeftQuotient (glCentralizer (x a))))
    (hν'1 : ∀ a, IsFiniteMeasureOnCompacts (ν' a)) (hν'2 : ∀ a, SigmaFinite (ν' a))
    (he : MeasurePreserving (piCentralizerQuotientHomeomorph x) ν (Measure.pi ν'))
    {τ : Type*} (s : Finset τ) (c : τ → ℂ)
    (g : τ → ∀ a, SchwartzBruhat (GeneralLinear (B.size a) F)) :
    leviKappaOrbitalIntegral κ B x ν (⇑(∑ j ∈ s, c j • SchwartzBruhat.piTensor (g j))) =
      ∑ j ∈ s, c j * ∏ a, kappaOrbitalIntegral κ (x a) (ν' a) (g j a) := by
  have := hν'1
  have := hν'2
  by_cases h : ∀ a, ∀ c ∈ glCentralizer (x a), (κ.comp determinant) c = 1
  · have hL := (leviKappaCharacter_trivial_iff κ B x).mpr h
    have hint := integrable_weightedOrbitFunction_pi x ν ν' he (leviKappaCharacter κ B)
      (fun a => κ.comp determinant) (leviKappaCharacter_coe κ B) hL h
      (fun a f => integrable_weightedOrbitFunction_of_isRegularSemisimple _
        (hκ.comp Matrix.GeneralLinearGroup.continuous_det) (x a) (hx a) (h a) (ν' a) f)
    have h1 : leviKappaOrbitalIntegral κ B x ν
        (⇑(∑ j ∈ s, c j • SchwartzBruhat.piTensor (g j))) =
        weightedOrbitalIntegralLinear x (leviKappaCharacter κ B) hL ν hint
          (∑ j ∈ s, c j • SchwartzBruhat.piTensor (g j)) := by
      unfold leviKappaOrbitalIntegral
      rw [dite_eq_left hL]
      rfl
    rw [h1, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, weightedOrbitalIntegralLinear_apply,
      weightedOrbitalIntegral_piTensor x ν ν' he _ _ (leviKappaCharacter_coe κ B) hL h]
    congr 1
    refine Finset.prod_congr rfl fun a _ => ?_
    unfold kappaOrbitalIntegral
    rw [dite_eq_left (h a)]
  · have hL : ¬ ∀ c ∈ twistedCentralizer (MonoidHom.id (B.Levi F)) x,
        leviKappaCharacter κ B c = 1 := fun h' => h ((leviKappaCharacter_trivial_iff κ B x).mp h')
    obtain ⟨a, ha⟩ := not_forall.mp h
    unfold leviKappaOrbitalIntegral
    rw [dite_eq_right hL]
    symm
    refine Finset.sum_eq_zero fun j _ => ?_
    rw [Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
    unfold kappaOrbitalIntegral
    rw [dite_eq_right ha]

end Levi

section Auxiliary

/-- A measure finite on compact sets on a coset space of a second-countable locally compact group
is σ-finite. -/
theorem sigmaFinite_leftQuotient {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [LocallyCompactSpace G] [SecondCountableTopology G] (H : Subgroup G)
    (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν] : SigmaFinite ν := by
  have := leftQuotient_locallyCompactSpace H
  have : SecondCountableTopology (LeftQuotient H) :=
    _root_.Topology.IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap H)
  infer_instance

/-- The image in the ambient group of a Haar measure on a closed subgroup of a second-countable
locally compact group is σ-finite. -/
theorem sigmaFinite_map_subtypeVal {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [MeasurableSpace G] [BorelSpace G] {H : Subgroup G} (hH : IsClosed (H : Set G))
    (μ : Measure H) [μ.IsHaarMeasure] : SigmaFinite (μ.map Subtype.val) := by
  have : LocallyCompactSpace H := hH.locallyCompactSpace
  have : SecondCountableTopology H := Topology.IsEmbedding.subtypeVal.secondCountableTopology
  exact hH.isClosedEmbedding_subtypeVal.measurableEmbedding.sigmaFinite_map

/-- Evaluation of a finite linear combination of Schwartz–Bruhat functions. -/
theorem schwartzBruhat_sum_smul_apply {X : Type*} [TopologicalSpace X] {τ : Type*}
    (s : Finset τ) (c : τ → ℂ) (f : τ → SchwartzBruhat X) (x : X) :
    (∑ j ∈ s, c j • f j : SchwartzBruhat X) x = ∑ j ∈ s, c j * f j x := by
  rw [Submodule.coe_sum, Finset.sum_apply]
  rfl

/-- Rescaling the quotient measure rescales the orbital integral. -/
theorem orbitalIntegral_smul_measure {G : Type*} [Group G] [TopologicalSpace G] (δ : G)
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))) (c : ℝ≥0)
    (f : G → ℂ) : orbitalIntegral δ (c • ν) f = (c : ℝ) • orbitalIntegral δ ν f :=
  twistedOrbitalIntegral_smul_measure (MonoidHom.id G) δ ν c f

/-- On a product test function, the character distribution of a finite external tensor product
is the product of the factor character distributions. -/
theorem distribution_external_piTensor {ι : Type*} [Fintype ι] [DecidableEq ι]
    {H : ι → Type*} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
    [∀ i, SecondCountableTopology (H i)]
    {W : ι → Type*} [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
    (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, IsFiniteMeasureOnCompacts (μ i)]
    [∀ i, (μ i).IsMulLeftInvariant]
    (ρ : ∀ i, Representation ℂ (H i) (W i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (f : ∀ i, SchwartzBruhat (H i)) :
    Character.distribution (Measure.pi μ) (FiniteTensor.external ρ)
        (FiniteTensor.isAdmissible_external ρ hρ) (SchwartzBruhat.piTensor f) =
      ∏ i, Character.distribution (μ i) (ρ i) (hρ i) (f i) := by
  rw [← twistedDistribution_one, ← PiTensorProduct.map_one,
    twistedDistribution_external_piTensor]
  · simp only [twistedDistribution_one]
  · exact hρ

end Auxiliary

section Detection

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [IsModuleTopology F E] {d m : ℕ}

/-- Let `h = ∑_j c_j ⊗_a k_{j,a}` be a finite combination of pure tensors on `M_H`, and `γ ∈ M_H`
with regular semisimple restrictions of the blocks, with block quotient measures `ν'_a`
compatible with `μH_a / τ'_a`. If the orbital integral of `h` at `γ` vanishes for every quotient
measure obtained from these block data, then `∑_j c_j ∏_a Λ(k_{j,a}, γ_a) = 0`. -/
theorem sum_prod_orbitalIntegral_eq_zero (σ₀ : E ≃ₐ[F] E) (hcyc : IsCyclicAlgebra σ₀ d)
    (b : Module.Basis (Fin d) F E) (B : BlockShape m)
    [∀ a, MeasurableSpace (GeneralLinear (B.size a) E)]
    [∀ a, BorelSpace (GeneralLinear (B.size a) E)]
    (μHa : ∀ a, Measure (GeneralLinear (B.size a) E)) [∀ a, (μHa a).IsHaarMeasure]
    [∀ a, (μHa a).IsMulRightInvariant]
    (h : SchwartzBruhat (B.Levi E)) {ι : Type*} (s : Finset ι) (dc : ι → ℂ)
    (k : ι → ∀ a, SchwartzBruhat (GeneralLinear (B.size a) E))
    (hk_eq : h = ∑ j ∈ s, dc j • SchwartzBruhat.piTensor (k j))
    (γ : B.Levi E) (hγ : ∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a)))
    (τ' : ∀ a, Measure (glCentralizer (γ a))) (hτ'1 : ∀ a, (τ' a).IsHaarMeasure)
    (hτ'2 : ∀ a, (τ' a).IsMulRightInvariant)
    (ν' : ∀ a, Measure (LeftQuotient (glCentralizer (γ a))))
    (hν'c : ∀ a, IsCompatible (glCentralizer (γ a)) (μHa a) (τ' a) (ν' a))
    (hO : ∀ (MH : Measure (twistedCentralizer (MonoidHom.id (B.Levi E)) γ)) [MH.IsHaarMeasure]
          [MH.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi E)) γ))),
          MH.map Subtype.val = Measure.pi (fun a => (τ' a).map Subtype.val) →
          IsCompatible (twistedCentralizer (MonoidHom.id (B.Levi E)) γ) (Measure.pi μHa) MH ν →
          MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν') →
          orbitalIntegral γ ν h = 0) :
    ∑ j ∈ s, dc j * ∏ a, orbitalIntegral (γ a) (ν' a) (k j a) = 0 := by
  have hcl : ∀ a, IsClosed ((glCentralizer (γ a) : Subgroup _) :
      Set (GeneralLinear (B.size a) E)) :=
    fun a => isClosed_twistedCentralizer (MonoidHom.id _) continuous_id (γ a)
  obtain ⟨MH, hMH1, hMH2, hMHmap, ν, hνc, heH⟩ := exists_compatible_piLeftQuotient
    (fun a => glCentralizer (γ a)) (twistedCentralizer (MonoidHom.id (B.Levi E)) γ)
    (mem_twistedCentralizer_pi γ) hcl μHa τ' hτ'1 hτ'2 ν' hν'c
  have := hMH1
  have := hMH2
  have : ∀ a, IsFiniteMeasureOnCompacts (ν' a) := fun a =>
    (hν'c a).regular.toIsFiniteMeasureOnCompacts
  have : ∀ a, SigmaFinite (ν' a) := fun a => sigmaFinite_leftQuotient _ _
  have hint : ∀ a (f : SchwartzBruhat (GeneralLinear (B.size a) E)),
      Integrable (twistedOrbitFunction (MonoidHom.id _) (γ a) f) (ν' a) := fun a f =>
    integrable_orbitFunction_of_isRegularSemisimple (γ a)
      (isRegularSemisimple_of_restrictionEmbedding hcyc b (hγ a)) (ν' a) f
  have hP := integrable_twistedOrbitFunction_pi γ ν ν' heH hint
  have hO' := hO MH ν hMHmap hνc heH
  rw [← orbitalIntegralLinear_apply γ ν hP, hk_eq, map_sum] at hO'
  refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_) hO'
  rw [map_smul, smul_eq_mul, orbitalIntegralLinear_apply, orbitalIntegral_piTensor γ ν ν' heH]

/-- If each `π_a` is a `κ`-lift of `τ_a`, the character of `τ₁ ⊗ ⋯ ⊗ τ_r` on `M_H` vanishes on
every test function `h` supported in the elements whose blocks have regular semisimple
restrictions, provided the orbital integral of `h` vanishes at every such `γ` for every quotient
measure on `M_{H,γ} \ M_H` obtained from block data: right Haar measures `τ'_a` on the block
centralizers, quotient measures `ν'_a` compatible with `μH_a / τ'_a`, a right Haar measure on
the centralizer of `γ` with the product image, and a compatible quotient measure carried to
`∏_a ν'_a`. -/
theorem distribution_pi_eq_zero_of_orbitalIntegral_eq_zero (σ₀ : E ≃ₐ[F] E)
    (hcyc : IsCyclicAlgebra σ₀ d) (κ : Fˣ →* Circle) (b : Module.Basis (Fin d) F E)
    (B : BlockShape m) (e : Fin B.length → E)
    {W : Fin B.length → Type uW} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a))
    (hτ : ∀ a, IsAdmissible (τ a))
    {V : Fin B.length → Type uV} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V a))
    (hπ : ∀ a, IsAdmissible (π a)) (A : ∀ a, Module.End ℂ (V a)) (c : Fin B.length → ℂ)
    (hlift : ∀ a, IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a))
    [∀ a, MeasurableSpace (GeneralLinear (B.size a * d) F)]
    [∀ a, BorelSpace (GeneralLinear (B.size a * d) F)]
    [∀ a, MeasurableSpace (GeneralLinear (B.size a) E)]
    [∀ a, BorelSpace (GeneralLinear (B.size a) E)]
    (μGa : ∀ a, Measure (GeneralLinear (B.size a * d) F)) [∀ a, (μGa a).IsHaarMeasure]
    (μHa : ∀ a, Measure (GeneralLinear (B.size a) E)) [∀ a, (μHa a).IsHaarMeasure]
    [∀ a, (μHa a).IsMulRightInvariant]
    (h : SchwartzBruhat (B.Levi E))
    (hh : ∀ γ : B.Levi E, h γ ≠ 0 →
      ∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a)))
    (hO : ∀ γ : B.Levi E, (∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a))) →
      ∀ (τ' : ∀ a, Measure (glCentralizer (γ a))) [∀ a, (τ' a).IsHaarMeasure]
        [∀ a, (τ' a).IsMulRightInvariant]
        (ν' : ∀ a, Measure (LeftQuotient (glCentralizer (γ a)))),
        (∀ a, IsCompatible (glCentralizer (γ a)) (μHa a) (τ' a) (ν' a)) →
        ∀ (MH : Measure (twistedCentralizer (MonoidHom.id (B.Levi E)) γ)) [MH.IsHaarMeasure]
          [MH.IsMulRightInvariant]
          (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id (B.Levi E)) γ))),
          MH.map Subtype.val = Measure.pi (fun a => (τ' a).map Subtype.val) →
          IsCompatible (twistedCentralizer (MonoidHom.id (B.Levi E)) γ) (Measure.pi μHa) MH ν →
          MeasurePreserving (piCentralizerQuotientHomeomorph γ) ν (Measure.pi ν') →
          orbitalIntegral γ ν h = 0) :
    Character.distribution (Measure.pi μHa) (B.blockTensor τ)
      (FiniteTensor.isAdmissible_external τ hτ) h = 0 := by
  classical
  obtain ⟨S, hSmem, hS⟩ : ∃ S : ∀ a, Set (GeneralLinear (B.size a) E),
      (∀ a x, x ∈ S a ↔ IsRegularSemisimple (restrictionEmbedding b (B.size a) x)) ∧
        ∀ a, IsOpen (S a) :=
    ⟨fun a => {x | IsRegularSemisimple (restrictionEmbedding b (B.size a) x)},
      fun _ _ => Iff.rfl, fun _ => isOpen_setOf_restriction_isRegularSemisimple b⟩
  obtain ⟨s, dc, k, hk_eq, hk⟩ :=
    SchwartzBruhat.exists_piTensor_decomposition_of_support h S hS
      (fun x hx a => (hSmem a (x a)).mpr (hh x hx a))
  obtain ⟨O, hOapp⟩ : ∃ O : ∀ a, SchwartzBruhat.supportedIn (S a) →ₗ[ℂ] ℂ, ∀ a v,
      O a v = Character.distribution (μHa a) (τ a) (hτ a)
        (v : SchwartzBruhat (GeneralLinear (B.size a) E)) :=
    ⟨fun a => (Character.distribution (μHa a) (τ a) (hτ a)).comp
      (SchwartzBruhat.supportedIn (S a)).subtype, fun a v => LinearMap.comp_apply _ _ _⟩
  let T : ∀ a, Set (SchwartzBruhat.supportedIn (S a) →ₗ[ℂ] ℂ) := fun a =>
    {t | ∃ (γa : GeneralLinear (B.size a) E)
      (_ : IsRegularSemisimple (restrictionEmbedding b (B.size a) γa))
      (τa : Measure (glCentralizer γa)) (_ : τa.IsHaarMeasure) (_ : τa.IsMulRightInvariant)
      (νa : Measure (LeftQuotient (glCentralizer γa))),
      IsCompatible (glCentralizer γa) (μHa a) τa νa ∧
        ∀ v : SchwartzBruhat.supportedIn (S a),
          t v = orbitalIntegral γa νa ((v : SchwartzBruhat (GeneralLinear (B.size a) E)) :
            GeneralLinear (B.size a) E → ℂ)}
  have hD : Character.distribution (Measure.pi μHa) (B.blockTensor τ)
      (FiniteTensor.isAdmissible_external τ hτ) h =
      ∑ j ∈ s, dc j * ∏ a, O a ⟨k j a, hk j a⟩ := by
    rw [hk_eq, map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [map_smul, smul_eq_mul, distribution_external_piTensor μHa τ hτ (k j)]
    simp only [hOapp]
  refine hD.trans ?_
  refine sum_prod_zero_of_factor_detection (V := fun a => SchwartzBruhat.supportedIn (S a)) s dc
    (fun j a => (⟨k j a, hk j a⟩ : SchwartzBruhat.supportedIn (S a))) T O ?_ ?_
  · intro t ht
    simp only [T, Set.mem_ofPred_eq] at ht
    choose γ hγ τ' hτ'1 hτ'2 ν' hν'c ht' using ht
    have := hτ'1
    have := hτ'2
    refine Eq.trans (Finset.sum_congr rfl fun j _ => ?_)
      (sum_prod_orbitalIntegral_eq_zero σ₀ hcyc b B μHa h s dc k hk_eq γ hγ τ' hτ'1 hτ'2 ν'
        hν'c (hO γ hγ τ' ν' hν'c))
    congr 1
    exact Finset.prod_congr rfl fun a _ => ht' a _
  · intro a v hv
    have hvsupp : ∀ y, (v : SchwartzBruhat (GeneralLinear (B.size a) E)) y ≠ 0 →
        IsRegularSemisimple (restrictionEmbedding b (B.size a) y) := fun y hy =>
      (hSmem a y).mp (SchwartzBruhat.mem_supportedIn.mp v.2 y hy)
    rw [hOapp]
    refine (hlift a).distribution_eq_zero (μGa a) (μHa a) v hvsupp ?_
    intro γa hγa τa _ _ νa hc
    have : IsFiniteMeasureOnCompacts νa := hc.regular.toIsFiniteMeasureOnCompacts
    have hint := fun f => integrable_orbitFunction_of_isRegularSemisimple γa
      (isRegularSemisimple_of_restrictionEmbedding hcyc b hγa) νa f
    have hz := hv ((orbitalIntegralLinear γa νa hint).comp
      (SchwartzBruhat.supportedIn (S a)).subtype)
      ⟨γa, hγa, τa, inferInstance, inferInstance, νa, hc, fun w => by
        rw [LinearMap.comp_apply, Submodule.subtype_apply, orbitalIntegralLinear_apply]⟩
    rw [LinearMap.comp_apply, Submodule.subtype_apply, orbitalIntegralLinear_apply] at hz
    exact hz

end Detection

section Main

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
variable {E : Type v} [Field E] [ValuativeRel E] [TopologicalSpace E]
  [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
  {d m : ℕ}

/-- The statement `CyclicInductionLeviLiftStatement` for arbitrary Borel measurable structures
on the blocks and on the Levi subgroups. -/
theorem cyclicInductionLeviLift_aux (σ₀ : E ≃ₐ[F] E) (hcyc : IsCyclicAlgebra σ₀ d)
    (κ : Fˣ →* Circle) (hκc : Continuous κ) (hκ : κ.ker = LocalClassField.normSubgroup F E)
    (b : Module.Basis (Fin d) F E) (B : BlockShape m) (e : Fin B.length → E)
    (he0 : ∀ a, e a ≠ 0) (hσe : ∀ a, σ₀ (e a) = (-1) ^ (B.size a * (d - 1)) * e a)
    {W : Fin B.length → Type uW} [∀ a, AddCommGroup (W a)] [∀ a, Module ℂ (W a)]
    (τ : ∀ a, Representation ℂ (GeneralLinear (B.size a) E) (W a))
    (hτ : ∀ a, IsAdmissible (τ a))
    {V : Fin B.length → Type uV} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (π : ∀ a, Representation ℂ (GeneralLinear (B.size a * d) F) (V a))
    (hπ : ∀ a, IsAdmissible (π a)) (A : ∀ a, Module.End ℂ (V a)) (c : Fin B.length → ℂ)
    (hlift : ∀ a, IsKappaLift b κ σ₀ (e a) (τ a) (hτ a) (π a) (hπ a) (A a) (c a))
    [mGa : ∀ a, MeasurableSpace (GeneralLinear (B.size a * d) F)]
    [hGa : ∀ a, BorelSpace (GeneralLinear (B.size a * d) F)]
    [mHa : ∀ a, MeasurableSpace (GeneralLinear (B.size a) E)]
    [hHa : ∀ a, BorelSpace (GeneralLinear (B.size a) E)]
    [mG : MeasurableSpace ((scaledBlockShape B d hcyc.pos).Levi F)]
    [hG : BorelSpace ((scaledBlockShape B d hcyc.pos).Levi F)]
    [mH : MeasurableSpace (B.Levi E)] [hH : BorelSpace (B.Levi E)]
    (μG : Measure ((scaledBlockShape B d hcyc.pos).Levi F)) [μG.IsHaarMeasure]
    (μH : Measure (B.Levi E)) [μH.IsHaarMeasure]
    (ψ : SchwartzBruhat ((scaledBlockShape B d hcyc.pos).Levi F))
    (g : SchwartzBruhat (B.Levi E))
    (hψ : ∀ x : (scaledBlockShape B d hcyc.pos).Levi F, ψ x ≠ 0 →
      ∀ a, IsRegularSemisimple (x a))
    (hg : ∀ γ : B.Levi E, g γ ≠ 0 →
      ∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a)))
    (hmatch : ∀ γ : B.Levi E,
      (∀ a, IsRegularSemisimple (restrictionEmbedding b (B.size a) (γ a))) →
        LeviKappaMatchAt b κ σ₀ B hcyc.pos e μG μH ψ g γ) :
    twistedDistribution μG ((scaledBlockShape B d hcyc.pos).blockTensor π)
        (FiniteTensor.isAdmissible_external π hπ)
        (leviTensorOperator (scaledBlockShape B d hcyc.pos) A) ψ =
      (∏ a, c a) * Character.distribution μH (B.blockTensor τ)
        (FiniteTensor.isAdmissible_external τ hτ) g := by
  classical
  have hd := hcyc.pos
  -- The Borel structures on the Levi subgroups are the product structures.
  obtain rfl : mG = MeasurableSpace.pi :=
    hG.measurable_eq.trans (Pi.borelSpace (ι := Fin B.length)
      (X := fun a => GeneralLinear (B.size a * d) F)).measurable_eq.symm
  obtain rfl : mH = MeasurableSpace.pi :=
    hH.measurable_eq.trans (Pi.borelSpace (ι := Fin B.length)
      (X := fun a => GeneralLinear (B.size a) E)).measurable_eq.symm
  -- Block Haar measures.
  choose μGa hμGa using fun a : Fin B.length =>
    (⟨Measure.haar, inferInstance⟩ :
      ∃ μ : Measure (GeneralLinear (B.size a * d) F), μ.IsHaarMeasure)
  choose μHa hμHa using fun a : Fin B.length =>
    (⟨Measure.haar, inferInstance⟩ : ∃ μ : Measure (GeneralLinear (B.size a) E), μ.IsHaarMeasure)
  have hμGr : ∀ a, (μGa a).IsMulRightInvariant := fun a =>
    generalLinear_isMulRightInvariant F _ (μGa a)
  have hμHr : ∀ a, (μHa a).IsMulRightInvariant := fun a =>
    generalLinear_isMulRightInvariant E _ (μHa a)
  obtain ⟨α, hα, rfl⟩ : ∃ α : ℝ≥0, α ≠ 0 ∧ μG = α • Measure.pi μGa :=
    ⟨Measure.haarScalarFactor μG _, (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne',
      Measure.isMulLeftInvariant_eq_smul μG _⟩
  obtain ⟨β, hβ, rfl⟩ : ∃ β : ℝ≥0, β ≠ 0 ∧ μH = β • Measure.pi μHa :=
    ⟨Measure.haarScalarFactor μH _, (Measure.haarScalarFactor_pos_of_isHaarMeasure _ _).ne',
      Measure.isMulLeftInvariant_eq_smul μH _⟩
  -- Decompose `ψ` into pure tensors of regularly supported functions and transfer each factor.
  obtain ⟨s, cψ, gψ, hψeq, hgψ⟩ := SchwartzBruhat.exists_piTensor_decomposition_of_support ψ
    (fun a => {x : GeneralLinear (B.size a * d) F | IsRegularSemisimple x})
    (fun a => isOpen_regularSemisimple _) (fun x hx a => hψ x hx a)
  have htr : ∀ (f : ∀ a, SchwartzBruhat (GeneralLinear (B.size a * d) F)) (a : Fin B.length),
      ∃ f' : SchwartzBruhat (GeneralLinear (B.size a) E),
        (∀ y, f' y ≠ 0 → IsRegularSemisimple (restrictionEmbedding b (B.size a) y)) ∧
          AreKappaMatching b κ σ₀ (e a) (μGa a) (μHa a) (gψ f a) f' := fun f a =>
    (cyclicInductionRegularTransfer F E σ₀ d (B.size a) hcyc κ hκ b (e a) (he0 a) (hσe a)
      (μGa a) (μHa a)).1 (gψ f a) (hgψ f a)
  choose g' hg'supp hg'match using htr
  set g'' : SchwartzBruhat (B.Levi E) := ∑ f ∈ s, cψ f • SchwartzBruhat.piTensor (g' f)
    with hg''_def
  -- The trace side.
  have htrace : twistedDistribution (Measure.pi μGa) ((scaledBlockShape B d hd).blockTensor π)
      (FiniteTensor.isAdmissible_external π hπ) (leviTensorOperator (scaledBlockShape B d hd) A)
      ψ = (∏ a, c a) * Character.distribution (Measure.pi μHa) (B.blockTensor τ)
        (FiniteTensor.isAdmissible_external τ hτ) g'' := by
    rw [hψeq, hg''_def, map_sum, map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ => ?_
    rw [map_smul, map_smul, smul_eq_mul, smul_eq_mul, leviTensorOperator,
      twistedDistribution_external_piTensor, distribution_external_piTensor, mul_left_comm,
      ← Finset.prod_mul_distrib]
    congr 1
    exact Finset.prod_congr rfl fun a _ =>
      (hlift a).trace_eq (μGa a) (μHa a) (gψ f a) (g' f a) (hgψ f a) (hg'supp f a)
        (hg'match f a)
    all_goals first | exact hτ | exact hπ
  -- The difference `β g - α g''` has vanishing character.
  set h : SchwartzBruhat (B.Levi E) := (β : ℂ) • g - (α : ℂ) • g'' with hh_def
  have hD : Character.distribution (Measure.pi μHa) (B.blockTensor τ)
      (FiniteTensor.isAdmissible_external τ hτ) h = 0 := by
    refine distribution_pi_eq_zero_of_orbitalIntegral_eq_zero σ₀ hcyc κ b B e τ hτ π hπ A c
      hlift μGa μHa h ?_ ?_
    · intro γ hγ a
      by_contra hna
      apply hγ
      have hg0 : g γ = 0 := by
        by_contra hg0
        exact hna (hg γ hg0 a)
      have hg''0 : g'' γ = 0 := by
        rw [hg''_def, schwartzBruhat_sum_smul_apply]
        refine Finset.sum_eq_zero fun f _ => ?_
        rw [SchwartzBruhat.piTensor_apply, Finset.prod_eq_zero (Finset.mem_univ a), mul_zero]
        by_contra h0
        exact hna (hg'supp f a _ h0)
      change (β : ℂ) * g γ - (α : ℂ) * g'' γ = 0
      rw [hg0, hg''0, mul_zero, mul_zero, sub_zero]
    · intro γ hγ τ' _ _ ν' hν'c MH _ _ ν hMHmap hνc heH
      have : ∀ a, IsFiniteMeasureOnCompacts (ν' a) := fun a =>
        (hν'c a).regular.toIsFiniteMeasureOnCompacts
      have : ∀ a, SigmaFinite (ν' a) := fun a => sigmaFinite_leftQuotient _ _
      have hint : ∀ a (f : SchwartzBruhat (GeneralLinear (B.size a) E)),
          Integrable (twistedOrbitFunction (MonoidHom.id _) (γ a) f) (ν' a) := fun a f =>
        integrable_orbitFunction_of_isRegularSemisimple (γ a)
          (isRegularSemisimple_of_restrictionEmbedding hcyc b (hγ a)) (ν' a) f
      have hP := integrable_twistedOrbitFunction_pi γ ν ν' heH hint
      -- Measures on the `G` side.
      choose τG hτG1 hτG2 hτGmap using fun a =>
        exists_restrictionCentralizer_measure b (γ a) (hγ a) (τ' a)
      have hclG : ∀ a, IsClosed ((glCentralizer (restrictionEmbedding b (B.size a) (γ a)) :
          Subgroup _) : Set (GeneralLinear (B.size a * d) F)) := fun a =>
        isClosed_twistedCentralizer (MonoidHom.id _) continuous_id _
      have hνG : ∀ a, ∃ νa : Measure (LeftQuotient
          (glCentralizer (restrictionEmbedding b (B.size a) (γ a)))),
          IsCompatible _ (μGa a) (τG a) νa := fun a => by
        have := hτG1 a
        have := hτG2 a
        have : LocallyCompactSpace (glCentralizer (restrictionEmbedding b (B.size a) (γ a))) :=
          (hclG a).locallyCompactSpace
        have : SecondCountableTopology
            (glCentralizer (restrictionEmbedding b (B.size a) (γ a))) :=
          Topology.IsEmbedding.subtypeVal.secondCountableTopology
        have : (μGa a).Regular :=
          Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
        have : (τG a).Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
        exact compatibleMeasureExists _ (hclG a) (μGa a) (τG a)
      choose νG' hνG'c using hνG
      have hνG'1 : ∀ a, IsFiniteMeasureOnCompacts (νG' a) := fun a =>
        (hνG'c a).regular.toIsFiniteMeasureOnCompacts
      have hνG'2 : ∀ a, SigmaFinite (νG' a) := fun a => sigmaFinite_leftQuotient _ _
      obtain ⟨MG, hMG1, hMG2, hMGmap, νG, hνGc, heG⟩ := exists_compatible_piLeftQuotient
        (fun a => glCentralizer (leviRestriction b B hd γ a))
        (twistedCentralizer (MonoidHom.id ((scaledBlockShape B d hd).Levi F))
          (leviRestriction b B hd γ))
        (mem_twistedCentralizer_pi (leviRestriction b B hd γ)) hclG μGa τG hτG1 hτG2 νG' hνG'c
      -- The two centralizer measures agree on `M_G`.
      have hmap : Measure.map (fun t : twistedCentralizer (MonoidHom.id (B.Levi E)) γ =>
            leviRestriction b B hd (t : B.Levi E)) MH =
          Measure.map (fun t : twistedCentralizer
            (MonoidHom.id ((scaledBlockShape B d hd).Levi F)) (leviRestriction b B hd γ) =>
            (t : (scaledBlockShape B d hd).Levi F)) MG := by
        have hres : ∀ a, Continuous (restrictionEmbedding b (B.size a) :
            GeneralLinear (B.size a) E → GeneralLinear (B.size a * d) F) := fun a =>
          (isClosedEmbedding_restrictionEmbedding b).continuous
        have hlr : Measurable (fun y : B.Levi E => fun a => restrictionEmbedding b (B.size a) (y a)) :=
          (continuous_pi fun a => (hres a).comp (continuous_apply a)).measurable
        have h1 : Measure.map (fun t : twistedCentralizer (MonoidHom.id (B.Levi E)) γ =>
            leviRestriction b B hd (t : B.Levi E)) MH =
            (MH.map Subtype.val).map
              (fun y : B.Levi E => fun a => restrictionEmbedding b (B.size a) (y a)) :=
          (Measure.map_map hlr measurable_subtype_coe).symm
        have : ∀ a, SigmaFinite (((τ' a).map Subtype.val).map
            (restrictionEmbedding b (B.size a))) := fun a => by
          rw [Measure.map_map (hres a).measurable measurable_subtype_coe]
          change SigmaFinite (Measure.map (fun t : glCentralizer (γ a) =>
            restrictionEmbedding b (B.size a) (t : GeneralLinear (B.size a) E)) (τ' a))
          rw [hτGmap a]
          have := hτG1 a
          exact sigmaFinite_map_subtypeVal (hclG a) (τG a)
        rw [h1, hMHmap, hMGmap, Measure.pi_map_pi fun a => (hres a).measurable.aemeasurable]
        congr 1
        funext a
        rw [Measure.map_map (hres a).measurable measurable_subtype_coe]
        exact hτGmap a
      have := hMG1
      have := hMG2
      have hm := hmatch γ hγ MH MG (β • ν) (α • νG) (hνc.smul_ambient hβ)
        (hνGc.smul_ambient hα) hmap
      have hsum : leviKappaOrbitalIntegral κ (scaledBlockShape B d hd) (leviRestriction b B hd γ)
          νG ψ = ∑ f ∈ s, cψ f * ∏ a, kappaOrbitalIntegral κ
            (restrictionEmbedding b (B.size a) (γ a)) (νG' a) (gψ f a) := by
        rw [hψeq]
        exact leviKappaOrbitalIntegral_sum κ (scaledBlockShape B d hd) hκc
          (leviRestriction b B hd γ) hγ νG νG' hνG'1 hνG'2 heG s cψ gψ
      rw [leviKappaOrbitalIntegral_smul_measure, orbitalIntegral_smul_measure, hsum,
        Complex.real_smul, Complex.real_smul] at hm
      have hLg'' : orbitalIntegralLinear γ ν hP g'' =
          (∏ a, inductionTransferFactor b κ σ₀ (e a) (γ a)) *
            ∑ f ∈ s, cψ f * ∏ a, kappaOrbitalIntegral κ
              (restrictionEmbedding b (B.size a) (γ a)) (νG' a) (gψ f a) := by
        rw [hg''_def, map_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun f _ => ?_
        rw [map_smul, smul_eq_mul, orbitalIntegralLinear_apply,
          orbitalIntegral_piTensor γ ν ν' heH, mul_left_comm, ← Finset.prod_mul_distrib]
        congr 1
        exact Finset.prod_congr rfl fun a _ =>
          (hg'match f a (γ a) (hγ a) (τ' a) (τG a) (ν' a) (νG' a) (hν'c a) (hνG'c a)
            (hτGmap a)).symm
      calc orbitalIntegral γ ν h = orbitalIntegralLinear γ ν hP h :=
            (orbitalIntegralLinear_apply γ ν hP h).symm
        _ = (β : ℂ) * orbitalIntegralLinear γ ν hP g - (α : ℂ) * orbitalIntegralLinear γ ν hP g''
          := by rw [hh_def, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
        _ = 0 := by
          rw [hLg'', orbitalIntegralLinear_apply]
          linear_combination (-1 : ℂ) * hm
  have hD' : (β : ℂ) * Character.distribution (Measure.pi μHa) (B.blockTensor τ)
      (FiniteTensor.isAdmissible_external τ hτ) g - (α : ℂ) *
      Character.distribution (Measure.pi μHa) (B.blockTensor τ)
      (FiniteTensor.isAdmissible_external τ hτ) g'' = 0 := by
    rw [← hD, hh_def, map_sub, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [twistedDistribution_smul_measure, htrace, distribution_smul_measure]
  linear_combination (-(∏ a, c a)) * hD'

/-- **`κ`-lifts on a block Levi subgroup** (Henniart–Herb 1995, §4.6; Henniart–Lemaire 2010,
3.7): proof of `CyclicInductionLeviLiftStatement`. -/
theorem cyclicInductionLeviLift : CyclicInductionLeviLiftStatement.{u, v, uV, uW} := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc κ hκc hκ b B e he0 hσe W _ _ τ hτ V _ _ π hπ A c
    hlift
  let mGa : ∀ a, MeasurableSpace (GeneralLinear (B.size a * d) F) := fun _ => borel _
  have hGa : ∀ a, BorelSpace (GeneralLinear (B.size a * d) F) := fun _ => ⟨rfl⟩
  let mHa : ∀ a, MeasurableSpace (GeneralLinear (B.size a) E) := fun _ => borel _
  have hHa : ∀ a, BorelSpace (GeneralLinear (B.size a) E) := fun _ => ⟨rfl⟩
  let mG : MeasurableSpace ((scaledBlockShape B d hcyc.pos).Levi F) := borel _
  have hG : BorelSpace ((scaledBlockShape B d hcyc.pos).Levi F) := ⟨rfl⟩
  let mH : MeasurableSpace (B.Levi E) := borel _
  have hH : BorelSpace (B.Levi E) := ⟨rfl⟩
  intro μG _ μH _ ψ g hψ hg hmatch
  exact cyclicInductionLeviLift_aux σ₀ hcyc κ hκc hκ b B e he0 hσe τ hτ π hπ A c hlift
    μG μH ψ g hψ hg hmatch

end Main

end Langlands.BaseChange

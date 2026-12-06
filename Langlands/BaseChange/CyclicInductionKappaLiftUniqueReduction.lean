import Langlands.BaseChange.CyclicInductionKappaLiftUniqueReductionStatement
import Langlands.BaseChange.CyclicInductionRegularTransferProof
import Langlands.BaseChange.RegularSetOpenConull
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.CharacterTwistTestValues
import Langlands.Representation.Category.UniverseLift

/-! # Uniqueness of κ-lifts from locally integrable κ-twisted characters -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open HarmonicAnalysis JacquetLanglands MeasureTheory

universe u v uV uV' uW uLift

private theorem isKappaIntertwiner_universeLift
    {F : Type u} [Field F] {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {κ : Fˣ →* Circle} {π : Representation ℂ (GeneralLinear n F) V}
    {A : Module.End ℂ V} (hA : IsKappaIntertwiner κ π A) :
    IsKappaIntertwiner κ (universeLiftRepresentation.{uLift} π)
      ((universeLiftEquiv.{uLift} π).toLinearEquiv.conj A) := by
  constructor
  · intro h
    apply hA.1
    apply LinearMap.ext
    intro x
    exact congrArg ULift.down (LinearMap.congr_fun h (ULift.up x))
  · intro g
    apply LinearMap.ext
    intro x
    apply ULift.ext
    exact LinearMap.congr_fun (hA.2 g) x.down

private theorem nonempty_equiv_of_kappaTwistedDistributions_proportional
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ}
    [T2Space (GeneralLinear n F)] [LocallyCompactSpace (GeneralLinear n F)]
    [TotallyDisconnectedSpace (GeneralLinear n F)]
    [MeasurableSpace (GeneralLinear n F)] [BorelSpace (GeneralLinear n F)]
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] {κ : Fˣ →* Circle}
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    {V' : Type uV'} [AddCommGroup V'] [Module ℂ V']
    {π : Representation ℂ (GeneralLinear n F) V} {π' : Representation ℂ (GeneralLinear n F) V'}
    (hπ : IsAdmissible π) (hπ' : IsAdmissible π') (hi : π.IsIrreducible) (hi' : π'.IsIrreducible)
    {A : Module.End ℂ V} {A' : Module.End ℂ V'}
    (hA : IsKappaIntertwiner κ π A) (hA' : IsKappaIntertwiner κ π' A') (c : ℂ)
    (hprop : ∀ φ : SchwartzBruhat (GeneralLinear n F),
      twistedDistribution μ π hπ A φ = c * twistedDistribution μ π' hπ' A' φ) :
    Nonempty (π.Equiv π') := by
  classical
  by_contra hne
  let e := universeLiftEquiv.{uV'} π
  let e' := universeLiftEquiv.{uV} π'
  let carriers : Bool → Type (max uV uV') := fun
    | false => ULift.{uV'} V
    | true => ULift.{uV} V'
  let _ : ∀ i, AddCommGroup (carriers i) := fun
    | false => ULift.addCommGroup
    | true => ULift.addCommGroup
  let _ : ∀ i, Module ℂ (carriers i) := fun
    | false => ULift.module'
    | true => ULift.module'
  let reps : ∀ i, Representation ℂ (GeneralLinear n F) (carriers i) := fun
    | false => universeLiftRepresentation.{uV'} π
    | true => universeLiftRepresentation.{uV} π'
  let ops : ∀ i, Module.End ℂ (carriers i) := fun
    | false => e.toLinearEquiv.conj A
    | true => e'.toLinearEquiv.conj A'
  have hr (i : Bool) : IsAdmissible (reps i) := by
    cases i
    · exact (isAdmissible_iff_of_equiv e).mp hπ
    · exact (isAdmissible_iff_of_equiv e').mp hπ'
  have hir (i : Bool) : (reps i).IsIrreducible := by
    cases i
    · exact (isIrreducible_iff_of_equiv e).mp hi
    · exact (isIrreducible_iff_of_equiv e').mp hi'
  have hpair : Pairwise fun i j => ¬ Nonempty ((reps i).Equiv (reps j)) := by
    intro i j hij ⟨B⟩
    cases i <;> cases j
    · exact hij rfl
    · exact hne ⟨e.trans (B.trans e'.symm)⟩
    · exact hne ⟨e.trans (B.symm.trans e'.symm)⟩
    · exact hij rfl
  have hop (i : Bool) : IsKappaIntertwiner κ (reps i) (ops i) := by
    cases i
    · exact isKappaIntertwiner_universeLift hA
    · exact isKappaIntertwiner_universeLift hA'
  obtain ⟨φ, hφ⟩ := exists_twistedDistribution_test_values_of_character μ reps hr hir hpair
    (fun g => (κ (GeneralLinear.determinant g) : ℂ)) (fun _ => Circle.coe_ne_zero _)
    ops (fun i => (hop i).1) (fun i => (hop i).2) (fun i => if i then 0 else 1)
  have hleft : twistedDistribution μ π hπ A φ = 1 := by
    rw [← twistedDistribution_eq_of_equivalent μ hπ (hr false) e A]
    exact hφ false
  have hright : twistedDistribution μ π' hπ' A' φ = 0 := by
    rw [← twistedDistribution_eq_of_equivalent μ hπ' (hr true) e' A']
    exact hφ true
  have h := hprop φ
  rw [hleft, hright, mul_zero] at h
  exact one_ne_zero h

/-- The two lift identities determine proportional regular character values. Locally
integrable character densities extend this proportionality to every test function. -/
theorem cyclicInductionKappaLiftUniqueFromLocalIntegrability :
    CyclicInductionKappaLiftUniqueReductionStatement.{u, v, uV, uV', uW} := by
  intro hLI hLI' F _ _ _ _ _ E _ _ _ _ _ _ _ σ₀ d m hcyc hm κ _ hker b e₀ he₀ hσe
    W _ _ τ hτ V _ _ π hπ A c V' _ _ π' hπ' A' c' _ hi hi'
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  intro hLift hLift'
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  let μF : Measure (GeneralLinear (m * d) F) := Measure.haar
  let μE : Measure (GeneralLinear m E) := Measure.haar
  have : μF.IsHaarMeasure := by dsimp [μF]; infer_instance
  have : μE.IsHaarMeasure := by dsimp [μE]; infer_instance
  let ratio := c / c'
  have hprop (φ : SchwartzBruhat (GeneralLinear (m * d) F)) (hφ : IsRegularSupported φ) :
      twistedDistribution μF π hπ A φ = ratio * twistedDistribution μF π' hπ' A' φ := by
    obtain ⟨f, hf, hmatch⟩ := (cyclicInductionRegularTransfer.{u, v}
      F E σ₀ d m hcyc κ hker b e₀ he₀ hσe μF μE).1 φ hφ
    rw [hLift.2.2 μF μE φ f hφ hf hmatch, hLift'.2.2 μF μE φ f hφ hf hmatch]
    change _ = (c / c') * _
    rw [← mul_assoc, div_mul_cancel₀ c hLift'.1]
  have hn := Nat.mul_pos hm hcyc.pos
  obtain ⟨Θ, hΘ, hloc⟩ := hLI F (m * d) hn κ π hπ hi A hLift.2.1
  obtain ⟨Θ', hΘ', hloc'⟩ := hLI' F (m * d) hn κ π' hπ' hi' A' hLift'.2.1
  obtain ⟨hregOpen, hregConull⟩ := regularSemisimpleOpenConull F (m * d)
  have hpoint (δ : GeneralLinear (m * d) F) (hδ : IsRegularSemisimple δ) :
      Θ δ = ratio * Θ' δ := by
    have hvalue := (hΘ.hasTwistedCharacterValue (hloc δ hδ)) μF
    obtain ⟨U, hU, hδU, hvalue'⟩ := (hΘ'.hasTwistedCharacterValue (hloc' δ hδ)) μF
    refine hvalue.unique ⟨U ∩ {x | IsRegularSemisimple x}, hU.inter hregOpen, ⟨hδU, hδ⟩, ?_⟩
    intro φ hφ
    rw [hprop φ (fun x hx => (hφ hx).2), hvalue' φ (fun x hx => (hφ hx).1), mul_assoc]
  have hae : ∀ᵐ δ ∂μF, Θ δ = ratio * Θ' δ := (ae_iff.mpr (hregConull μF)).mono hpoint
  apply nonempty_equiv_of_kappaTwistedDistributions_proportional
    μF hπ hπ' hi hi' hLift.2.1 hLift'.2.1 ratio
  intro φ
  rw [(hΘ μF).2 φ, (hΘ' μF).2 φ, ← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [hae] with δ hδ
  rw [hδ, mul_left_comm]

end Langlands.BaseChange

import Langlands.BaseChange.DiscreteSeriesSigmaLiftStatement
import Langlands.BaseChange.SigmaDiscreteEllipticNonvanishingReduction
import Langlands.BaseChange.SigmaLiftNormTwist
import Langlands.BaseChange.SigmaLiftTransport
import Langlands.BaseChange.TwistedCharacter.FiniteDimensional
import Langlands.BaseChange.TwistedPseudoCoefficientSmallRank
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Category.UniverseLift
import Langlands.Representation.Induction.BinaryProduct
import Langlands.Representation.IrreducibleLine
import Langlands.Representation.RankinSelberg.RankOneCharacterReductionProof
import Langlands.Representation.Smooth.Schur.Proof

/-! # Discrete-series σ-lifts in ranks zero and one -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory

universe u v uV uW

private theorem scalar_determinant_of_rank_le_one {F : Type u} [Field F]
    {n : ℕ} (hn : n ≤ 1) (g : GeneralLinear n F) :
    scalar (determinant g) = g := by
  have h : n = 0 ∨ n = 1 := by omega
  rcases h with rfl | rfl
  · have := subsingleton_of_rank_eq_zero (R := F) rfl
    exact Subsingleton.elim _ _
  · exact RankinSelberg.scalar_determinant_rankOne g

private theorem exists_character_equiv_of_rank_le_one
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (hn : n ≤ 1)
    {V : Type uV} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π)
    (hi : π.IsIrreducible) :
    ∃ ω : Quasicharacter F,
      Nonempty ((characterRepresentation (ω.toMonoidHom.comp determinant)).Equiv π) ∧
      (IsSquareIntegrable π → ∀ a, ‖(ω a : ℂ)‖ = 1) := by
  have := hi
  have := CharacterSeparation.nontrivial_of_isIrreducible hi
  obtain ⟨χ, ⟨hloc, hχ⟩, _⟩ := admissibleSchur_centralCharacter π hπ hi
  let ω : Quasicharacter F :=
    ⟨χ.comp scalarToCenter, hloc.continuous.comp
      ((scalarContinuous (n := n) (R := F)).continuous.subtype_mk _)⟩
  obtain ⟨x, hx⟩ := exists_ne (0 : V)
  have hact (g : GeneralLinear n F) (w : V) :
      π g w = (ω (determinant g) : ℂ) • w := by
    have h := hχ (scalarToCenter (determinant g)) w
    change π (scalar (determinant g)) w = _ at h
    rw [scalar_determinant_of_rank_le_one hn] at h
    exact h
  let T : (characterRepresentation (ω.toMonoidHom.comp determinant)).IntertwiningMap π :=
    ⟨LinearMap.toSpanSingleton ℂ V x, fun g => LinearMap.ext fun c => by
      change ((ω (determinant g) : ℂ) * c) • x = π g (c • x)
      rw [hact, smul_smul]⟩
  have hT : T ≠ 0 := fun h => hx (by
    simpa [T] using congrArg (fun t => t (1 : ℂ)) h)
  have hsurj := (Representation.IsIrreducible.surjective_or_eq_zero T).resolve_right hT
  refine ⟨ω, ⟨T.ofBijective ⟨smul_left_injective ℂ hx, hsurj⟩⟩, ?_⟩
  intro h a
  let : MeasurableSpace (GeneralLinear n F ⧸ Subgroup.center (GeneralLinear n F)) :=
    centralQuotientMeasurableSpace F n
  have := centralQuotientBorelSpace F n
  obtain ⟨μ, hμ⟩ := exists_isHaarMeasure_centralQuotient F n
  obtain ⟨_, c, _⟩ := h μ
  have heq : (ω a : ℂ) = (c.character (scalarToCenter a) : ℂ) :=
    smul_left_injective ℂ hx ((hχ (scalarToCenter a) x).symm.trans (c.acts _ x))
  rw [heq, c.norm_eq_one]

private theorem trivial_character_integral {G : Type*} [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    (h : IsAdmissible (Representation.trivial ℂ G ℂ)) :
    IsCharacterFunction (Representation.trivial ℂ G ℂ) h (fun _ => 1) := by
  have hc := (finiteDimensionalTwistedCharacter (Representation.trivial ℂ G ℂ) h 1).1
  have hid : (1 : Module.End ℂ ℂ) ∘ₗ 1 = LinearMap.id := rfl
  apply isTwistedCharacterFunction_one_iff.mp
  simpa [hid, LinearMap.trace_id, Representation.trivial] using hc

private theorem isTemperedRep_of_subsingleton_quotient
    {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Subsingleton (G ⧸ Subgroup.center G)]
    {V : Type*} [AddCommGroup V] [Module ℂ V] [Nontrivial V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ)
    (χ : Subgroup.center G →* ℂˣ) (hχ : HasCentralCharacterRep ρ χ)
    (hunit : ∀ z, ‖(χ z : ℂ)‖ = 1) :
    IsTemperedRep ρ := by
  have hker : IsOpen (χ.ker : Set (Subgroup.center G)) :=
    isOpen_ker_of_scalar_action ρ hρ.1 (Subgroup.center G).subtype continuous_subtype_val χ hχ
  let c : UnitaryCentralCharacter ρ := ⟨χ, hker, hunit, hχ⟩
  intro μ _
  refine ⟨hρ, c, fun ℓ x ε _ => ?_⟩
  have hc : c.coefficientNorm ℓ x = fun _ => c.coefficientNorm ℓ x 1 :=
    funext fun q => congrArg _ (Subsingleton.elim q 1)
  rw [hc]
  exact memLp_const _

/-- For rank at most one, every irreducible admissible representation has a σ-lift with
constant `1`, given by the norm pullback of its determinant character. When the lower
representation is square-integrable, the lift is σ-discrete. -/
theorem discreteSeriesSigmaLift_of_rank_le_one
    (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [Algebra F E] [TopologicalSpace E] [IsTopologicalRing E]
    [IsModuleTopology F E] (σ : E ≃ₐ[F] E) (l n : ℕ) (hσ : IsCyclicAlgebra σ l)
    (hn : n ≤ 1) :
    letI : Module.Finite F E := hσ.1
    haveI := LocalFieldTopology.generalLinear_t2Space F n
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F n
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
    haveI := generalLinear_t2Space_of_finite F E n
    haveI := generalLinear_locallyCompactSpace_of_finite F E n
    haveI := generalLinear_totallyDisconnectedSpace_of_finite F E n
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (π : Representation ℂ (GeneralLinear n F) V) (hπ : IsAdmissible π), π.IsIrreducible →
      ∃ (W : Type uW) (_ : AddCommGroup W) (_ : Module ℂ W)
        (ρ : Representation ℂ (GeneralLinear n E) W) (hρ : IsAdmissible ρ)
        (A : SigmaIntertwiner σ n ρ),
        ρ.IsIrreducible ∧ IsSigmaLift σ l π hπ ρ hρ A 1 ∧
          (IsSquareIntegrable π → IsSigmaDiscreteSeries σ n ρ) := by
  let : Module.Finite F E := hσ.1
  let := LocalFieldTopology.generalLinear_t2Space F n
  let := LocalFieldTopology.generalLinear_locallyCompactSpace F n
  let := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F n
  let := generalLinear_t2Space_of_finite F E n
  let := generalLinear_locallyCompactSpace_of_finite F E n
  let := generalLinear_totallyDisconnectedSpace_of_finite F E n
  intro V _ _ π hπ hi
  obtain ⟨ω, ⟨eπ⟩, hω⟩ := exists_character_equiv_of_rank_le_one hn π hπ hi
  let π₀ := Representation.trivial ℂ (GeneralLinear n F) ℂ
  let P₀ := Representation.trivial ℂ (GeneralLinear n E) ℂ
  have hπ₀ : IsAdmissible π₀ := ⟨fun _ => ⟨⊤, fun _ => rfl⟩, fun _ => inferInstance⟩
  have hP₀ : IsAdmissible P₀ := ⟨fun _ => ⟨⊤, fun _ => rfl⟩, fun _ => inferInstance⟩
  let A₀ : SigmaIntertwiner σ n P₀ :=
    Representation.Equiv.mk (LinearEquiv.refl ℂ ℂ) (fun _ => rfl)
  have h₀ : IsSigmaLift σ l π₀ hπ₀ P₀ hP₀ A₀ 1 := by
    let : MeasurableSpace (GeneralLinear n F) := borel _
    let : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    let : MeasurableSpace (GeneralLinear n E) := borel _
    let : BorelSpace (GeneralLinear n E) := ⟨rfl⟩
    refine ⟨one_ne_zero, ?_⟩
    intro μF _ μE _ φ f hmatch
    change twistedDistribution μE P₀ hP₀ 1 φ = _
    rw [twistedDistribution_one, one_mul, (trivial_character_integral hP₀ μE).2,
      (trivial_character_integral hπ₀ μF).2]
    simpa only [mul_one] using concordantIntegrableIntegralEquality F E σ l n hσ μF μE
      φ f (φ.continuous.integrable_of_hasCompactSupport φ.hasCompactSupport)
      (f.continuous.integrable_of_hasCompactSupport f.hasCompactSupport) hmatch
  obtain ⟨hπω, hPω, Aω, _, hLift⟩ :=
    sigmaLiftFieldTwist F E σ l n hσ ℂ ℂ π₀ hπ₀ P₀ hP₀ A₀ 1 h₀ ω
  let η := (ω.toMonoidHom.comp (Units.map (Algebra.norm F : E →* F))).comp
    (determinant (n := n))
  let Pω := characterRepresentation η
  let ρ := universeLiftRepresentation.{uW} Pω
  let e := universeLiftEquiv.{uW} Pω
  have hρ := (isAdmissible_universeLift_iff Pω).2 hPω
  have hPωi := Pω.isIrreducible_of_complex_finrank_eq_one (Module.finrank_self ℂ)
  have hρi := (isIrreducible_universeLift_iff Pω).2 hPωi
  refine ⟨ULift.{uW} ℂ, inferInstance, inferInstance, ρ, hρ, Aω.transport e,
    hρi, hLift.transport hπ eπ hρ e, ?_⟩
  intro hπsq
  refine ⟨hρ, hρi, ?_, ⟨Aω.transport e⟩, ?_⟩
  · have : Subsingleton (GeneralLinear n E ⧸ Subgroup.center (GeneralLinear n E)) := by
      refine ⟨fun a b => ?_⟩
      obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective a
      obtain ⟨b, rfl⟩ := QuotientGroup.mk_surjective b
      exact QuotientGroup.eq.mpr (generalLinear_mem_center_of_rank_le_one hn _)
    let ζ := η.comp (Subgroup.center (GeneralLinear n E)).subtype
    have hζ : HasCentralCharacterRep ρ ζ := fun _ _ => rfl
    exact isTemperedRep_of_subsingleton_quotient ρ hρ ζ hζ
      (fun z => hω hπsq (Units.map (Algebra.norm F) (determinant z.val)))
  · intro B hB
    have := B.length_le
    omega

end Langlands.BaseChange

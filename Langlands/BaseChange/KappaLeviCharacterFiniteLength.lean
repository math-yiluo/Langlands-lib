import Langlands.BaseChange.KappaLeviCharacterIrreducible
import Langlands.BaseChange.TwistedCharacter.CharacterTwistDevissage
import Langlands.BaseChange.TwistedLeviJacquetIrreducible

/-! # Determinant-twisted character densities of finite-length Levi representations -/

noncomputable section

namespace Langlands.BaseChange

open GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory

universe u uV

/-- A finite-length admissible block Levi representation with a determinant-character-covariant
endomorphism has a twisted character density, locally constant at blockwise regular semisimple
elements. -/
def KappaLeviCharacterFiniteLengthStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (n : ℕ), 0 < n →
    ∀ (B : BlockShape n) (κ : Fˣ →* Circle),
    haveI : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
    haveI : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
    haveI : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
      fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
    ∀ {V : Type uV} [AddCommGroup V] [Module ℂ V]
      (ρ : Representation ℂ (B.Levi F) V) (hρ : IsAdmissible ρ),
      (SmoothRep.of ρ hρ.1).HasFiniteLength →
      ∀ A : Module.End ℂ V, (∀ m : B.Levi F,
        ρ m ∘ₗ A = (leviKappaCharacter κ B m : ℂ) • (A ∘ₗ ρ m)) →
      ∃ Θ : B.Levi F → ℂ, IsTwistedCharacterFunction ρ hρ A Θ ∧
        ∀ m : B.Levi F, (∀ i, IsRegularSemisimple (m i)) → ∀ᶠ x in nhds m, Θ x = Θ m

theorem kappaLeviCharacterFiniteLength : KappaLeviCharacterFiniteLengthStatement.{u, uV} := by
  intro F _ _ _ _ _ n hn B κ V _ _ ρ hρ hlen A hA
  have : ∀ i, T2Space (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_t2Space F (B.size i)
  have : ∀ i, LocallyCompactSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_locallyCompactSpace F (B.size i)
  have : ∀ i, TotallyDisconnectedSpace (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (B.size i)
  have : ∀ i, SecondCountableTopology (GeneralLinear (B.size i) F) :=
    fun i => LocalFieldTopology.generalLinear_secondCountableTopology F (B.size i)
  let _ : MeasurableSpace (B.Levi F) := borel (B.Levi F)
  have : BorelSpace (B.Levi F) := ⟨rfl⟩
  let μ : Measure (B.Levi F) := Measure.haar
  have : μ.IsHaarMeasure := inferInstanceAs Measure.haar.IsHaarMeasure
  let loc (Θ : B.Levi F → ℂ) : Prop :=
    ∀ m : B.Levi F, (∀ i, IsRegularSemisimple (m i)) → ∀ᶠ x in nhds m, Θ x = Θ m
  let L : Submodule ℂ (Distribution (B.Levi F)) :=
    { carrier := {D | ∃ Θ : B.Levi F → ℂ, LocallyIntegrable Θ μ ∧ loc Θ ∧
        ∀ f : SchwartzBruhat (B.Levi F), D f = ∫ x, f x * Θ x ∂μ}
      zero_mem' := ⟨fun _ => 0, locallyIntegrable_zero,
        fun _ _ => Filter.Eventually.of_forall fun _ => rfl, fun f => by simp⟩
      add_mem' := by
        rintro D E ⟨Θ, hΘ, hΘloc, hD⟩ ⟨Ψ, hΨ, hΨloc, hE⟩
        refine ⟨Θ + Ψ, hΘ.add hΨ, ?_, ?_⟩
        · intro m hm
          filter_upwards [hΘloc m hm, hΨloc m hm] with x hx hy
          simp only [Pi.add_apply, hx, hy]
        · intro f
          change D f + E f = ∫ x, f x * (Θ x + Ψ x) ∂μ
          simp_rw [hD f, hE f, mul_add]
          exact (integral_add
            (hΘ.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport)
            (hΨ.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport)).symm
      smul_mem' := by
        rintro a D ⟨Θ, hΘ, hΘloc, hD⟩
        refine ⟨a • Θ, hΘ.smul a, ?_, ?_⟩
        · intro m hm
          exact (hΘloc m hm).mono fun _ hx => congrArg (a • ·) hx
        · intro f
          change a * D f = ∫ x, f x * (a * Θ x) ∂μ
          simp_rw [hD f, mul_left_comm (f _) a, integral_const_mul] }
  let χ (m : B.Levi F) : ℂ := (leviKappaCharacter κ B m : ℂ)
  have hχ : ∀ m, χ m ≠ 0 := fun _ => Circle.coe_ne_zero _
  have hD : twistedDistribution μ ρ hρ A ∈ L := by
    apply twistedDistribution_mem_of_finiteLength_character μ χ hχ L
      (SmoothRep.of ρ hρ.1) hρ hlen A hA
    intro D hD hIrr _ AD hAD
    obtain ⟨Θ, hΘ, hloc⟩ :=
      kappaLeviCharacterIrreducible F n hn B κ D.representation hD hIrr AD hAD
    exact ⟨Θ, (hΘ μ).1, hloc, (hΘ μ).2⟩
  obtain ⟨Θ, hΘ, hloc, hEq⟩ := hD
  refine ⟨Θ, ?_, hloc⟩
  intro ν hν
  have hScale : ν = ν.haarScalarFactor μ • μ := Measure.isMulLeftInvariant_eq_smul ν μ
  refine ⟨locallyIntegrable_iff.mpr fun K hK => ?_, fun f => ?_⟩
  · rw [IntegrableOn, hScale, Measure.restrict_smul]
    exact (hΘ.integrableOn_isCompact hK).smul_measure_nnreal
  · rw [TwistedLeviPaleyWiener.twistedDistribution_eq_smul_of_measure μ ν hScale,
      LinearMap.smul_apply, hEq f]
    conv_rhs => rw [hScale, integral_smul_nnreal_measure]
    rfl

end Langlands.BaseChange

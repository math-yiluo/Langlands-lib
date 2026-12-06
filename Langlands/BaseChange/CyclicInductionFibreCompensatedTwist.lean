import Langlands.BaseChange.CyclicInductionTwistLiftProof
import Langlands.Representation.Twist.AdmissibilityProof

/-! # Compensated determinant twists of the two trace sums for cyclic induction -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis Langlands.JacquetLanglands

universe u v uI uJ uV uW

private theorem isOpen_ker_of_locallyConstant_value {G : Type*} [Group G] [TopologicalSpace G]
    (χ : G →* ℂˣ) (hχ : IsLocallyConstant (fun g => (χ g : ℂ))) :
    IsOpen (χ.ker : Set G) := by
  have hker : (χ.ker : Set G) = {g | (χ g : ℂ) = 1} := by
    ext g
    exact ⟨fun h => congrArg Units.val (MonoidHom.mem_ker.mp h),
      fun h => MonoidHom.mem_ker.mpr (Units.ext h)⟩
  rw [hker]
  exact hχ.isOpen_fiber 1

/-- Simultaneous determinant twists by `χ` and its norm pullback preserve the common
`HasSum` identity on regularly supported matching pairs. The lower intertwiners are the
same linear maps and the two families keep their coefficients. -/
def CyclicInductionFibreCompensatedTwistStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (E : Type v) [Field E] [ValuativeRel E] [TopologicalSpace E]
    [IsNonarchimedeanLocalField E] [Algebra F E] [FiniteDimensional F E] [IsModuleTopology F E]
    (m d : ℕ) (b : Module.Basis (Fin d) F E) (κ : Fˣ →* Circle) (σ₀ : E ≃ₐ[F] E)
    (e₀ : E) (χ : Fˣ →* ℂˣ),
    Continuous (fun z : Fˣ => (χ z : ℂ)) →
    haveI := LocalFieldTopology.generalLinear_t2Space F (m * d)
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
    haveI := LocalFieldTopology.generalLinear_t2Space E m
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace E m
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
    letI : MeasurableSpace (GeneralLinear (m * d) F) := borel _
    haveI : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear m E) := borel _
    haveI : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
    let χG : GeneralLinear (m * d) F →* ℂˣ := χ.comp GeneralLinear.determinant
    let χH : GeneralLinear m E →* ℂˣ :=
      (χ.comp (LocalClassField.normUnits F E)).comp GeneralLinear.determinant
    ∀ (μG : Measure (GeneralLinear (m * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear m E)) [μH.IsHaarMeasure]
      (I : Type uI) (J : Type uJ) (W : I → Type uW) (V : J → Type uV)
      [∀ i, AddCommGroup (W i)] [∀ i, Module ℂ (W i)]
      [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
      (τ : ∀ i, Representation ℂ (GeneralLinear m E) (W i))
      (π : ∀ j, Representation ℂ (GeneralLinear (m * d) F) (V j))
      (hτ : ∀ i, IsAdmissible (τ i)) (hπ : ∀ j, IsAdmissible (π j))
      (A : ∀ j, Module.End ℂ (V j)) (a : I → ℂ) (c : J → ℂ),
      (∀ j, IsKappaIntertwiner κ (π j) (A j)) →
      (∀ (Φ : SchwartzBruhat (GeneralLinear (m * d) F))
        (f : SchwartzBruhat (GeneralLinear m E)),
        IsRegularSupported Φ →
        (∀ h : GeneralLinear m E, f h ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m h)) →
        AreKappaMatching b κ σ₀ e₀ μG μH Φ f →
        ∃ s : ℂ, HasSum (fun i => a i * Character.distribution μH (τ i) (hτ i) f) s ∧
          HasSum (fun j => c j * twistedDistribution μG (π j) (hπ j) (A j) Φ) s) →
      ∃ (hτχ : ∀ i, IsAdmissible (twist χH (τ i))) (hπχ : ∀ j, IsAdmissible (twist χG (π j))),
        (∀ j, IsKappaIntertwiner κ (twist χG (π j)) (A j)) ∧
        ∀ (Φ : SchwartzBruhat (GeneralLinear (m * d) F))
          (f : SchwartzBruhat (GeneralLinear m E)),
          IsRegularSupported Φ →
          (∀ h : GeneralLinear m E, f h ≠ 0 → IsRegularSemisimple (restrictionEmbedding b m h)) →
          AreKappaMatching b κ σ₀ e₀ μG μH Φ f →
          ∃ s : ℂ, HasSum (fun i => a i * Character.distribution μH (twist χH (τ i)) (hτχ i) f) s ∧
            HasSum (fun j => c j * twistedDistribution μG (twist χG (π j)) (hπχ j) (A j) Φ) s

theorem cyclicInductionFibreCompensatedTwist :
    CyclicInductionFibreCompensatedTwistStatement.{u, v, uI, uJ, uV, uW} := by
  intro F _ _ _ _ E _ _ _ _ _ _ _ m d b κ σ₀ e₀ χ hχ
    χG χH μG _ μH _ I J W V _ _ _ _ τ π hτ hπ A a c hA hsum
  have := LocalFieldTopology.generalLinear_t2Space F (m * d)
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F (m * d)
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F (m * d)
  have := LocalFieldTopology.generalLinear_t2Space E m
  have := LocalFieldTopology.generalLinear_locallyCompactSpace E m
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace E m
  let : MeasurableSpace (GeneralLinear (m * d) F) := borel _
  have : BorelSpace (GeneralLinear (m * d) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear m E) := borel _
  have : BorelSpace (GeneralLinear m E) := ⟨rfl⟩
  have hχlc := isLocallyConstant_units_character χ hχ
  have hN : Continuous (LocalClassField.normUnits F E) :=
    (continuous_algebraNorm_of_moduleTopology (F := F) (E := E)).units_map (Algebra.norm F)
  have hχG : IsLocallyConstant (fun g => (χG g : ℂ)) :=
    hχlc.comp_continuous Matrix.GeneralLinearGroup.continuous_det
  have hχH : IsLocallyConstant (fun g => (χH g : ℂ)) :=
    hχlc.comp_continuous (hN.comp Matrix.GeneralLinearGroup.continuous_det)
  have hτχ (i : I) : IsAdmissible (twist χH (τ i)) :=
    (isAdmissible_twist_iff χH (τ i) (isOpen_ker_of_locallyConstant_value χH hχH)).mpr (hτ i)
  have hπχ (j : J) : IsAdmissible (twist χG (π j)) :=
    (isAdmissible_twist_iff χG (π j) (isOpen_ker_of_locallyConstant_value χG hχG)).mpr (hπ j)
  refine ⟨hτχ, hπχ, ?_, ?_⟩
  · intro j
    refine ⟨(hA j).1, fun g => ?_⟩
    ext x
    have hx := LinearMap.congr_fun ((hA j).2 g) x
    simp only [LinearMap.comp_apply, LinearMap.smul_apply] at hx
    change (χG g : ℂ) • π j g (A j x) =
      (κ (GeneralLinear.determinant g) : ℂ) • A j ((χG g : ℂ) • π j g x)
    rw [hx, map_smul, smul_comm]
  · intro Φ f hΦ hf hmatch
    let Φχ := schwartzBruhatWeight (fun g => (χG g : ℂ)) hχG Φ
    let fχ := schwartzBruhatWeight (fun g => (χH g : ℂ)) hχH f
    have hΦχ : IsRegularSupported Φχ := fun g hg => hΦ g (left_ne_zero_of_mul hg)
    have hfχ (h : GeneralLinear m E) (hh : fχ h ≠ 0) :
        IsRegularSemisimple (restrictionEmbedding b m h) := hf h (left_ne_zero_of_mul hh)
    have hmatchχ : AreKappaMatching b κ σ₀ e₀ μG μH Φχ fχ :=
      AreKappaMatching.mul_det b κ σ₀ e₀ μG μH Φ f χ hmatch
    obtain ⟨s, hsτ, hsπ⟩ := hsum Φχ fχ hΦχ hfχ hmatchχ
    refine ⟨s, ?_, ?_⟩
    · have hterms := funext fun i =>
        congrArg (a i * ·) (distribution_twist_eq_weight μH χH hχH (τ i) (hτ i) (hτχ i) f)
      exact hterms.symm ▸ hsτ
    · have hterms := funext fun j => congrArg (c j * ·)
        (twistedDistribution_twist_eq_weight μG χG hχG (π j) (hπ j) (hπχ j) (A j) Φ)
      exact hterms.symm ▸ hsπ

end Langlands.BaseChange

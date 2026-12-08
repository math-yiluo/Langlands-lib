import Langlands.BaseChange.CharacterFunction
import Langlands.BaseChange.ExternalTensorTwistedCharacter
import Langlands.BaseChange.TwistedLeviJacquetIrreducible

/-! # Character densities of external tensor products -/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory HarmonicAnalysis JacquetLanglands
open scoped TensorProduct

universe uI uG uV

section ProductMeasure

variable {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {H : ι → Type uG} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
  [∀ i, MeasurableSpace (H i)] [∀ i, BorelSpace (H i)]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

private theorem productDensity
    (μ : ∀ i, Measure (H i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsHaarMeasure]
    (ρ : ∀ i, Representation ℂ (H i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (A : ∀ i, Module.End ℂ (V i)) (Θ : ∀ i, H i → ℂ)
    (hInt : ∀ i, LocallyIntegrable (Θ i) (μ i))
    (hDist : ∀ i (f : SchwartzBruhat (H i)),
      twistedDistribution (μ i) (ρ i) (hρ i) (A i) f = ∫ y, f y * Θ i y ∂(μ i)) :
    LocallyIntegrable (fun x => ∏ i, Θ i (x i)) (Measure.pi μ) ∧
      ∀ f : SchwartzBruhat (∀ i, H i),
        twistedDistribution (Measure.pi μ) (FiniteTensor.external ρ)
            (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map A) f =
          ∫ x, f x * (∏ i, Θ i (x i)) ∂(Measure.pi μ) := by
  have hLoc : LocallyIntegrable (fun x => ∏ i, Θ i (x i)) (Measure.pi μ) := by
    rw [locallyIntegrable_iff]
    intro K hK
    let Kᵢ (i : ι) := Function.eval i '' K
    have hBox : IntegrableOn (fun x => ∏ i, Θ i (x i)) (Set.univ.pi Kᵢ) (Measure.pi μ) := by
      rw [IntegrableOn, Measure.restrict_pi_pi]
      exact Integrable.fintype_prod_dep fun i =>
        (hInt i).integrableOn_isCompact (hK.image (continuous_apply i))
    exact hBox.mono_set fun x hx i _ => ⟨x, hx, rfl⟩
  let θ (x : ∀ i, H i) := ∏ i, Θ i (x i)
  have hTest (f : SchwartzBruhat (∀ i, H i)) :
      Integrable (fun x => f x * θ x) (Measure.pi μ) :=
    hLoc.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport
  let I : SchwartzBruhat (∀ i, H i) →ₗ[ℂ] ℂ :=
    { toFun := fun f => ∫ x, f x * θ x ∂(Measure.pi μ)
      map_add' := fun f g => by
        change (∫ x, (f x + g x) * θ x ∂(Measure.pi μ)) =
          (∫ x, f x * θ x ∂(Measure.pi μ)) + ∫ x, g x * θ x ∂(Measure.pi μ)
        simp_rw [add_mul]
        exact integral_add (hTest f) (hTest g)
      map_smul' := fun a f => by
        change (∫ x, (a * f x) * θ x ∂(Measure.pi μ)) =
          a * ∫ x, f x * θ x ∂(Measure.pi μ)
        simp_rw [mul_assoc, integral_const_mul] }
  let D := twistedDistribution (Measure.pi μ) (FiniteTensor.external ρ)
    (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map A)
  have hSpan : Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor (X := H))) ≤
      LinearMap.ker (D - I) := by
    apply Submodule.span_le.mpr
    rintro _ ⟨f, rfl⟩
    apply LinearMap.mem_ker.mpr
    change D (SchwartzBruhat.piTensor f) - I (SchwartzBruhat.piTensor f) = 0
    rw [sub_eq_zero]
    change twistedDistribution (Measure.pi μ) (FiniteTensor.external ρ)
        (FiniteTensor.isAdmissible_external ρ hρ) (PiTensorProduct.map A)
        (SchwartzBruhat.piTensor f) =
      ∫ x, (∏ i, f i (x i)) * (∏ i, Θ i (x i)) ∂(Measure.pi μ)
    rw [twistedDistribution_external_piTensor μ ρ hρ A f]
    simp_rw [hDist, ← Finset.prod_mul_distrib]
    exact (integral_fintype_prod_eq_prod (fun i y => f i y * Θ i y)).symm
  rw [SchwartzBruhat.span_piTensor] at hSpan
  refine ⟨hLoc, fun f => ?_⟩
  have hZero := LinearMap.mem_ker.mp (hSpan (Submodule.mem_top (x := f)))
  exact sub_eq_zero.mp hZero

end ProductMeasure

variable {ι : Type uI} [Fintype ι] [DecidableEq ι]
  {H : ι → Type uG} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
  [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
  [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
  {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]

/-- The pointwise product of factor twisted character densities represents the twisted
distribution of the finite external tensor product with the tensor product endomorphism. -/
theorem isTwistedCharacterFunction_external
    (ρ : ∀ i, Representation ℂ (H i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (A : ∀ i, Module.End ℂ (V i)) (Θ : ∀ i, H i → ℂ)
    (hΘ : ∀ i, IsTwistedCharacterFunction (ρ i) (hρ i) (A i) (Θ i)) :
    IsTwistedCharacterFunction (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
      (PiTensorProduct.map A) (fun x => ∏ i, Θ i (x i)) := by
  let _ : ∀ i, MeasurableSpace (H i) := fun i => borel (H i)
  have _ : ∀ i, BorelSpace (H i) := fun i => ⟨rfl⟩
  let μ : ∀ i, Measure (H i) := fun i => Measure.haar
  have hμ := productDensity μ ρ hρ A Θ (fun i => (hΘ i (μ i)).1)
    (fun i => (hΘ i (μ i)).2)
  have hHaar : ∀ (m' : MeasurableSpace (∀ i, H i)) [BorelSpace (∀ i, H i)]
      (ν : Measure (∀ i, H i)) [ν.IsHaarMeasure],
      LocallyIntegrable (fun x => ∏ i, Θ i (x i)) ν ∧
        ∀ f : SchwartzBruhat (∀ i, H i),
          twistedDistribution ν (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
              (PiTensorProduct.map A) f = ∫ x, f x * (∏ i, Θ i (x i)) ∂ν := by
    intro m' hm' ν hν
    obtain rfl : m' = MeasurableSpace.pi :=
      (@BorelSpace.measurable_eq _ _ m' hm').trans
        (@BorelSpace.measurable_eq _ _ MeasurableSpace.pi Pi.borelSpace).symm
    let r := ν.haarScalarFactor (Measure.pi μ)
    have hScale : ν = r • Measure.pi μ := Measure.isMulLeftInvariant_eq_smul ν (Measure.pi μ)
    refine ⟨locallyIntegrable_iff.mpr fun K hK => ?_, fun f => ?_⟩
    · rw [IntegrableOn, hScale, Measure.restrict_smul]
      exact (hμ.1.integrableOn_isCompact hK).smul_measure_nnreal
    · rw [TwistedLeviPaleyWiener.twistedDistribution_eq_smul_of_measure _ _ hScale,
        LinearMap.smul_apply, hμ.2 f]
      calc
        _ = ∫ x, f x * (∏ i, Θ i (x i)) ∂(r • Measure.pi μ) := by
          rw [integral_smul_nnreal_measure]
          rfl
        _ = _ := congrArg (fun η => ∫ x, f x * (∏ i, Θ i (x i)) ∂η) hScale.symm
  let m : MeasurableSpace (∀ i, H i) := borel (∀ i, H i)
  have _ : BorelSpace (∀ i, H i) := ⟨rfl⟩
  intro ν _
  exact hHaar m ν

/-- Finite external tensor products multiply global twisted character densities. -/
def ExternalTensorCharacterFunctionStatement : Prop :=
  ∀ {ι : Type uI} [Fintype ι] [DecidableEq ι]
    {H : ι → Type uG} [∀ i, Group (H i)] [∀ i, TopologicalSpace (H i)]
    [∀ i, IsTopologicalGroup (H i)] [∀ i, SecondCountableTopology (H i)]
    [∀ i, T2Space (H i)] [∀ i, LocallyCompactSpace (H i)] [∀ i, TotallyDisconnectedSpace (H i)]
    {V : ι → Type uV} [∀ i, AddCommGroup (V i)] [∀ i, Module ℂ (V i)]
    (ρ : ∀ i, Representation ℂ (H i) (V i)) (hρ : ∀ i, IsAdmissible (ρ i))
    (A : ∀ i, Module.End ℂ (V i)) (Θ : ∀ i, H i → ℂ),
    (∀ i, IsTwistedCharacterFunction (ρ i) (hρ i) (A i) (Θ i)) →
    IsTwistedCharacterFunction (FiniteTensor.external ρ) (FiniteTensor.isAdmissible_external ρ hρ)
      (PiTensorProduct.map A) (fun x => ∏ i, Θ i (x i))

theorem externalTensorCharacterFunction : ExternalTensorCharacterFunctionStatement.{uI, uG, uV} := by
  intro ι _ _ H _ _ _ _ _ _ _ V _ _ ρ hρ A Θ hΘ
  exact isTwistedCharacterFunction_external ρ hρ A Θ hΘ

end Langlands.BaseChange

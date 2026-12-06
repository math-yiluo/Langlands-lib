import Langlands.HarmonicAnalysis.Distribution.ClopenCutoff
import Langlands.HarmonicAnalysis.UnitConjugation.OrbitalVanishingTransport
import Langlands.HarmonicAnalysis.UnitConjugation.SubgroupRegularOrbitalDensityStatement

/-! # Transport of regular subgroup orbital vanishing -/

noncomputable section

namespace Langlands.HarmonicAnalysis

open MeasureTheory QuotientIntegration UnitConjugation Whittaker.BruhatCompatibleSupport

universe u v

section Transport

variable {A : Type v} [Ring A] [TopologicalSpace A] [IsTopologicalRing A]
  [MeasurableSpace Aˣ] [BorelSpace Aˣ] {Γ : Subgroup Aˣ}

/-- A homeomorphism carrying one orbit map to another transports subgroup orbital vanishing. -/
theorem subgroupOrbitalVanishingAt_iff_of_homeomorph {X X' : A} (φ : A ≃ₜ A)
    (hφ : ∀ g : Aˣ, φ (((g⁻¹ : Aˣ) : A) * X * (g : A)) = ((g⁻¹ : Aˣ) : A) * X' * (g : A))
    (f : SchwartzBruhat A) :
    SubgroupOrbitalVanishingAt Γ X' f ↔
      SubgroupOrbitalVanishingAt Γ X (Hecke.TestFunction.pullback φ f) :=
  orbitMapVanishingWith_iff_of_homeomorph
    (fun H _ ν => ν.restrict (subgroupOrbitCell H Γ)) φ hφ f

variable {F : Type u} [Field F] [Algebra F A] [FiniteDimensional F A]

/-- Translation by a central element preserves regular subgroup orbital vanishing. -/
theorem RegularSubgroupOrbitalVanishing.translate_central {f : SchwartzBruhat A}
    (hf : RegularSubgroupOrbitalVanishing F Γ f) {Z : A} (hZ : ∀ Y : A, Y * Z = Z * Y) :
    RegularSubgroupOrbitalVanishing F Γ (translateTest Z f) := by
  intro X hX
  refine (subgroupOrbitalVanishingAt_iff_of_homeomorph (Homeomorph.addRight Z) (fun g => ?_) f).1
    (hf (X + Z) ((add_central_mem_regularSet_iff hZ X).2 hX))
  change ((g⁻¹ : Aˣ) : A) * X * (g : A) + Z = ((g⁻¹ : Aˣ) : A) * (X + Z) * (g : A)
  rw [mul_add, add_mul, mul_assoc ((g⁻¹ : Aˣ) : A) Z, ← hZ (g : A), ← mul_assoc,
    Units.inv_mul, one_mul]

/-- Scalar dilation preserves regular subgroup orbital vanishing. -/
theorem RegularSubgroupOrbitalVanishing.scalarDilation [ContinuousConstSMul F A]
    {f : SchwartzBruhat A} (hf : RegularSubgroupOrbitalVanishing F Γ f) (s : Fˣ) :
    RegularSubgroupOrbitalVanishing F Γ (scalarDilation s f) := by
  intro X hX
  refine (subgroupOrbitalVanishingAt_iff_of_homeomorph (Homeomorph.smul s⁻¹) (fun g => ?_) f).1
    (hf ((↑s⁻¹ : F) • X) ((smul_mem_regularSet_iff (Units.ne_zero _) X).2 hX))
  change (↑s⁻¹ : F) • (((g⁻¹ : Aˣ) : A) * X * (g : A)) =
    ((g⁻¹ : Aˣ) : A) * ((↑s⁻¹ : F) • X) * (g : A)
  rw [mul_smul_comm, smul_mul_assoc]

/-- A clopen cutoff invariant under the subgroup preserves regular subgroup orbital vanishing. -/
theorem RegularSubgroupOrbitalVanishing.clopenCutoff [Γ.Normal] (hΓ : IsOpen (Γ : Set Aˣ))
    {V : Set A} (hV : IsClopen V)
    (hInv : ∀ u ∈ Γ, ∀ X : A, conjugationHomeomorph u X ∈ V ↔ X ∈ V)
    {f : SchwartzBruhat A} (hf : RegularSubgroupOrbitalVanishing F Γ f) :
    RegularSubgroupOrbitalVanishing F Γ (clopenCutoff hV f) := by
  intro X hX _ _ μG _ μH _ _ ν hν hconv
  rw [subgroupOrbitalDistribution_apply]
  by_cases hx : X ∈ V
  · have hEq : Set.EqOn (orbitalIntegrand X (Whittaker.BruhatCompatibleSupport.clopenCutoff hV f))
        (orbitalIntegrand X f)
        (subgroupOrbitCell (conjugationCentralizer X) Γ) := by
      rintro q ⟨g, hg, rfl⟩
      simp only [leftQuotientMap_apply, orbitalIntegrand_mk]
      apply clopenCutoff_apply_of_mem
      simpa only [conjugationHomeomorph_apply, inv_inv] using (hInv g⁻¹ (Γ.inv_mem hg) X).mpr hx
    rw [setIntegral_congr_fun (isClopen_subgroupOrbitCell _ Γ hΓ).2.measurableSet hEq,
      ← subgroupOrbitalDistribution_apply X Γ ν hconv f]
    exact hf X hX μG μH ν hν hconv
  · apply setIntegral_eq_zero_of_forall_eq_zero
    rintro q ⟨g, hg, rfl⟩
    simp only [leftQuotientMap_apply, orbitalIntegrand_mk]
    apply clopenCutoff_apply_of_notMem
    simpa only [conjugationHomeomorph_apply, inv_inv] using (hInv g⁻¹ (Γ.inv_mem hg) X).not.mpr hx

end Transport

/-- Regular subgroup orbital vanishing is preserved by central translations, scalar dilations,
and cutoffs on subgroup-invariant clopen subsets. -/
def SubgroupOrbitalVanishingTransportStatement : Prop :=
  ∀ (F : Type u) [Field F] (A : Type v) [Ring A] [Algebra F A] [FiniteDimensional F A]
    [TopologicalSpace A] [IsTopologicalRing A] [ContinuousConstSMul F A]
    [MeasurableSpace Aˣ] [BorelSpace Aˣ] (Γ : Subgroup Aˣ) [Γ.Normal],
    IsOpen (Γ : Set Aˣ) →
      ∀ f : SchwartzBruhat A, RegularSubgroupOrbitalVanishing F Γ f →
        (∀ Z : A, (∀ Y : A, Y * Z = Z * Y) →
          RegularSubgroupOrbitalVanishing F Γ (translateTest Z f)) ∧
        (∀ s : Fˣ, RegularSubgroupOrbitalVanishing F Γ (scalarDilation s f)) ∧
        (∀ (V : Set A) (hV : IsClopen V),
          (∀ u ∈ Γ, ∀ X : A, conjugationHomeomorph u X ∈ V ↔ X ∈ V) →
          RegularSubgroupOrbitalVanishing F Γ (clopenCutoff hV f))

theorem subgroupOrbitalVanishingTransport : SubgroupOrbitalVanishingTransportStatement.{u, v} := by
  intro F _ A _ _ _ _ _ _ _ _ Γ _ hΓ f hf
  exact ⟨fun _ hZ => hf.translate_central hZ, hf.scalarDilation,
    fun _ hV hInv => hf.clopenCutoff hΓ hV hInv⟩

end Langlands.HarmonicAnalysis

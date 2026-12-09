import Langlands.BaseChange.CompactJacquetChamberIntegral
import Langlands.BaseChange.CharacterFunction
import Langlands.Group.GL.AdjacentMergeShape
import Langlands.Representation.CuspidalSupport.FiniteBlockShapes

/-! # Decomposition of a determinant-twisted trace by slope chambers -/

noncomputable section

namespace Langlands.BaseChange

open Correspondence GeneralLinear HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

universe u uV

/-- A twisted character density computes the trace for any Haar measure with a Borel
measurable-space instance, including the product measurable space of a Levi. -/
theorem IsTwistedCharacterFunction.apply_haar
    {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [T2Space G]
    [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [m : MeasurableSpace G] [BorelSpace G]
    {V : Type uV} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ G V}
    {hρ : IsAdmissible ρ} {A : Module.End ℂ V} {Θ : G → ℂ}
    (hΘ : IsTwistedCharacterFunction ρ hρ A Θ) (μ : Measure G) [μ.IsHaarMeasure] :
    LocallyIntegrable Θ μ ∧ ∀ f : SchwartzBruhat G,
      twistedDistribution μ ρ hρ A f = ∫ g, f g * Θ g ∂μ := by
  obtain rfl : m = borel G := BorelSpace.measurable_eq
  exact hΘ μ

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {n : ℕ}
  {V : Type uV} [AddCommGroup V] [Module ℂ V]
  (ρ : Representation ℂ (GeneralLinear (n + 1) F.Carrier) V)
  (κ : F.Carrierˣ →* Circle) (hκ : Continuous κ) (hρ : IsAdmissible ρ)
  (A : Module.End ℂ V) (hA : IsKappaIntertwiner κ ρ A)

local notation "δ" => LocalFieldData.leviModulus (LocalFieldData.ofInstances F.Carrier)
local notation "ρJ" => fun B : BlockShape (n + 1) => BlockShape.normalizedJacquetOf B (δ B) ρ
local notation "AJ" => fun B : BlockShape (n + 1) => kappaNormalizedJacquetEnd B hA

private theorem exists_succBlockShape (B : BlockShape (n + 1)) :
    ∃ (k : ℕ) (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1), succBlockShape r hr = B := by
  let r (i : Fin B.length) := B.size i - 1
  have hrSize (i : Fin B.length) : r i + 1 = B.size i :=
    Nat.sub_add_cancel (B.positive i)
  have hr : ∑ i, (r i + 1) = n + 1 := by simp only [hrSize, B.sum_eq]
  exact ⟨B.length, r, hr, BlockShape.ext_of_size rfl hrSize⟩

set_option maxHeartbeats 1600000 in
/-- The chamber comparison at volume-one Haar normalization for locally constant
regular character densities. -/
theorem compactJacquetChamberIntegral_of_characterFunctions
    (B : BlockShape (n + 1)) (hJ : IsAdmissible (ρJ B))
    (ΘG : GeneralLinear (n + 1) F.Carrier → ℂ) (ΘM : B.Levi F.Carrier → ℂ)
    (hΘG : IsTwistedCharacterFunction ρ hρ A ΘG)
    (hΘM : IsTwistedCharacterFunction (ρJ B) hJ (AJ B) ΘM)
    (hlocG : ∀ g, IsRegularSemisimple g → ∀ᶠ x in nhds g, ΘG x = ΘG g)
    (hlocM : ∀ l, (∀ i, IsRegularSemisimple (l i)) → ∀ᶠ x in nhds l, ΘM x = ΘM l)
    (f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier)) :
    (∫ g in compactJacquetSlopeSaturation B, f g * ΘG g ∂sphericalHaar F n) =
      ∫ l in compactJacquetRegularLeviChamber B,
        kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM l
          ∂orbitalDescentLeviHaar F.Carrier B := by
  obtain ⟨k, r, hr, rfl⟩ := exists_succBlockShape B
  let B := succBlockShape r hr
  let fM := kappaParabolicConstantTerm F.Carrier B κ hκ f
  let _ : (orbitalDescentLeviHaar F.Carrier B).IsHaarMeasure :=
    orbitalDescentLeviHaar_isHaarMeasure F.Carrier B
  have hfG : Integrable (fun g => f g * ΘG g) (sphericalHaar F n) := by
    simpa only [smul_eq_mul] using
      (hΘG.apply_haar (sphericalHaar F n)).1.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) f.continuous f.hasCompactSupport
  have hfM : Integrable (fun l => fM l * ΘM l) (orbitalDescentLeviHaar F.Carrier B) := by
    simpa only [smul_eq_mul] using
      (hΘM.apply_haar (orbitalDescentLeviHaar F.Carrier B)).1.integrable_smul_left_of_hasCompactSupport
        (𝕜 := ℂ) fM.continuous fM.hasCompactSupport
  have hv : (sphericalHaar F n).real (integralGL F.Carrier (n + 1)) = 1 := by
    rw [← sphericalOpenSubgroup_eq_integralGL F n]
    exact sphericalHaar_real_self F n
  simpa only [hv, Complex.ofReal_one, one_mul] using
    compactJacquetChamberIntegral F r hr ρ κ hκ hρ A hA hJ (sphericalHaar F n)
      ΘG ΘM (fun g hg => hΘG.hasTwistedCharacterValue (hlocG g hg))
      (fun l hl => hΘM.hasTwistedCharacterValue (hlocM l hl))
      f hfG.integrableOn hfM.integrableOn

/-- For a determinant-character-covariant endomorphism, the trace at spherical Haar
normalization is the sum of the normalized Jacquet integrals over regular Levi slope chambers
when the character densities are locally constant on their respective regular loci. -/
def CompactJacquetChamberTraceStatement : Prop :=
  ∀ (hJ : ∀ B, IsAdmissible (ρJ B))
    (ΘG : GeneralLinear (n + 1) F.Carrier → ℂ) (ΘM : ∀ B : BlockShape (n + 1), B.Levi F.Carrier → ℂ),
    IsTwistedCharacterFunction ρ hρ A ΘG →
    (∀ B, IsTwistedCharacterFunction (ρJ B) (hJ B) (AJ B) (ΘM B)) →
    (∀ g, IsRegularSemisimple g → ∀ᶠ x in nhds g, ΘG x = ΘG g) →
    (∀ B l, (∀ i, IsRegularSemisimple (l i)) → ∀ᶠ x in nhds l, ΘM B x = ΘM B l) →
    ∀ f : SchwartzBruhat (GeneralLinear (n + 1) F.Carrier),
      twistedDistribution (sphericalHaar F n) ρ hρ A f =
        ∑' B : BlockShape (n + 1), ∫ l in compactJacquetRegularLeviChamber B,
          kappaParabolicConstantTerm F.Carrier B κ hκ f l * ΘM B l
            ∂orbitalDescentLeviHaar F.Carrier B

set_option maxHeartbeats 1600000 in
theorem compactJacquetChamberTrace : CompactJacquetChamberTraceStatement F ρ κ hκ hρ A hA := by
  classical
  intro hJ ΘG ΘM hΘG hΘM hlocG hlocM f
  let G := GeneralLinear (n + 1) F.Carrier
  let μ := sphericalHaar F n
  let R : Set G := {g | IsRegularSemisimple g}
  let U (B : BlockShape (n + 1)) : Set G := compactJacquetSlopeSaturation B
  let φ (g : G) := f g * ΘG g
  have hφ : Integrable φ μ := by
    simpa only [φ, smul_eq_mul] using
      (hΘG.apply_haar μ).1.integrable_smul_left_of_hasCompactSupport (𝕜 := ℂ)
        f.continuous f.hasCompactSupport
  have hconull : ∀ᵐ g ∂μ, g ∈ R := by
    simpa only [R, Set.mem_ofPred_eq, not_not] using
      measure_eq_zero_iff_ae_notMem.mp ((regularSemisimpleOpenConull F.Carrier (n + 1)).2 μ)
  obtain ⟨hopen, hdisj, hcover⟩ := compactJacquetSlopePartition F.Carrier (n + 1)
  have hcover' : (⋃ B, U B) = R := hcover
  have hsum : μ = Measure.sum (fun B => μ.restrict (U B)) := by
    calc
      μ = μ.restrict R := (Measure.restrict_eq_self_of_ae_mem hconull).symm
      _ = _ := by
        rw [← hcover', Measure.restrict_iUnion hdisj (fun B => (hopen B).measurableSet)]
  calc
    _ = ∫ g, φ g ∂μ := (hΘG.apply_haar μ).2 f
    _ = ∑' B, ∫ g in U B, φ g ∂μ := by
      have he := integral_sum_measure (hsum ▸ hφ)
      rwa [← hsum] at he
    _ = _ := tsum_congr fun B =>
      compactJacquetChamberIntegral_of_characterFunctions F ρ κ hκ hρ A hA B (hJ B) ΘG (ΘM B)
        hΘG (hΘM B) hlocG (hlocM B) f

end Langlands.BaseChange

import Langlands.BaseChange.CompactJacquetExternalChamber
import Langlands.BaseChange.KappaLeviCharacterFiniteLength
import Langlands.BaseChange.KappaRefinedJacquetPairedSpan
import Langlands.HarmonicAnalysis.Distribution.WeightedDensity
import Langlands.Representation.Parabolic.IrreducibleOppositeJacquetFiniteLengthProof

/-! # The product slope chamber formula for finite-length Levi representations -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange

open Correspondence GeneralLinear Geometric HarmonicAnalysis JacquetLanglands MeasureTheory
  RankinSelberg TraceFormula TwistedVanDijk Unramified
open scoped BigOperators

universe u uV

private abbrev RepresentsTrace {X : Type*} [TopologicalSpace X] [MeasurableSpace X]
    (μ : Measure X) (D : Distribution X) (θ : X → ℂ) : Prop :=
  LocallyIntegrable θ μ ∧ ∀ f : SchwartzBruhat X, D f = ∫ x, f x * θ x ∂μ

private theorem integral_add_densities {X : Type*} [TopologicalSpace X] [T2Space X]
    [MeasurableSpace X] [BorelSpace X]
    {μ : Measure X} {θ ψ : X → ℂ} (hθ : LocallyIntegrable θ μ) (hψ : LocallyIntegrable ψ μ)
    (f : SchwartzBruhat X) (U : Set X) :
    (∫ x in U, f x * (θ x + ψ x) ∂μ) =
      (∫ x in U, f x * θ x ∂μ) + ∫ x in U, f x * ψ x ∂μ := by
  simp_rw [mul_add]
  exact integral_add
    (hθ.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport).integrableOn
    (hψ.integrable_smul_left_of_hasCompactSupport f.continuous f.hasCompactSupport).integrableOn

private theorem representsTrace_ae_eq {X : Type*} [TopologicalSpace X] [T2Space X]
    [LocallyCompactSpace X] [SecondCountableTopology X] [TotallyDisconnectedSpace X]
    [MeasurableSpace X] [BorelSpace X] {μ : Measure X} {D : Distribution X}
    {θ ψ : X → ℂ} (hθ : RepresentsTrace μ D θ) (hψ : RepresentsTrace μ D ψ) :
    θ =ᵐ[μ] ψ := by
  have h := Distribution.ae_eq_of_density_eq_on_open
    (μ := μ) isOpen_univ hθ.1 hψ.1 (fun f _ => by
      simpa only [mul_comm] using (hθ.2 f).symm.trans (hψ.2 f))
  rwa [Measure.restrict_univ] at h

attribute [local instance] heckeFieldTopology heckeFieldValuativeRel heckeFieldLocalField
  heckeGeneralLinearTopology heckeGeneralLinearTopologicalGroup heckeGeneralLinearT2
  heckeGeneralLinearMeasurable heckeGeneralLinearBorel
  LocalFieldTopology.generalLinear_locallyCompactSpace
  LocalFieldTopology.generalLinear_secondCountableTopology
  LocalFieldTopology.generalLinear_totallyDisconnectedSpace

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) {k n : ℕ}
  (r : Fin k → ℕ) (hr : ∑ i, (r i + 1) = n + 1)

local notation "B" => succBlockShape r hr
local notation "T" => LocalFieldData.ofInstances F.Carrier

variable (S : BlockRefinement (succBlockShape r hr)) (κ : F.Carrierˣ →* Circle)

local notation "M" => BlockShape.Levi B F.Carrier
set_option quotPrecheck false in
local notation "H" => (∀ i : Fin k, (S i).Levi F.Carrier)
local notation "μ" => orbitalDescentLeviHaar F.Carrier B
local notation "ν" => Measure.pi (fun i : Fin k => orbitalDescentLeviHaar F.Carrier (S i))
local notation "U" => compactJacquetProductSaturation (F := F.Carrier) B S
local notation "W" => compactJacquetProductChamber (F := F.Carrier) B S
local notation "fJ" => kappaRefinedConstantTerm F.Carrier B S κ

private local instance : CharZero F.Carrier := Algebra.charZero_of_charZero (Padic p) F.Carrier

private local instance : (orbitalDescentLeviHaar F.Carrier (succBlockShape r hr)).IsHaarMeasure :=
  orbitalDescentLeviHaar_isHaarMeasure F.Carrier B

private local instance :
    (Measure.pi (fun i : Fin k => orbitalDescentLeviHaar F.Carrier (S i))).IsHaarMeasure := by
  let : ∀ i : Fin k, (orbitalDescentLeviHaar F.Carrier (S i)).IsHaarMeasure :=
    fun i => orbitalDescentLeviHaar_isHaarMeasure F.Carrier (S i)
  infer_instance

private theorem exists_refinedConstantTerm_test (hκ : Continuous κ) (f : SchwartzBruhat M) :
    ∃ g : SchwartzBruhat H, ∀ m, g m = fJ f m := by
  let L := kappaRefinedConstantTermLinear F.Carrier B S κ hκ
  change ∃ g : SchwartzBruhat H, ∀ m, g m = L f m
  have hf : f ∈ Submodule.span ℂ (Set.range (SchwartzBruhat.piTensor
      (X := fun i : Fin k => GeneralLinear (r i + 1) F.Carrier))) := by
    rw [SchwartzBruhat.span_piTensor]
    exact Submodule.mem_top
  induction hf using Submodule.span_induction with
  | mem _ hf =>
    obtain ⟨g, rfl⟩ := hf
    refine ⟨SchwartzBruhat.piTensor (fun i =>
      kappaParabolicConstantTerm F.Carrier (S i) κ hκ (g i)), fun m => ?_⟩
    exact (kappaRefinedConstantTermTensor F.Carrier B S κ hκ g m).symm
  | zero =>
    rw [map_zero]
    exact ⟨0, fun _ => rfl⟩
  | add g g' _ _ hg hg' =>
    obtain ⟨l, hl⟩ := hg
    obtain ⟨l', hl'⟩ := hg'
    exact ⟨l + l', fun m => by rw [map_add, Pi.add_apply]; exact congrArg₂ (· + ·) (hl m) (hl' m)⟩
  | smul c g _ hg =>
    obtain ⟨l, hl⟩ := hg
    exact ⟨c • l, fun m => by rw [map_smul, Pi.smul_apply]; exact congrArg (c • ·) (hl m)⟩

/-- Trace pairs with locally integrable densities satisfying the chamber identity. -/
private def chamberTracePairs (hκ : Continuous κ) :
    Submodule ℂ (Distribution M × Distribution H) where
  carrier := {D | ∃ (Θ : M → ℂ) (Ξ : H → ℂ),
    RepresentsTrace μ D.1 Θ ∧ RepresentsTrace ν D.2 Ξ ∧
      ∀ f : SchwartzBruhat M, (∫ x in U, f x * Θ x ∂μ) = ∫ m in W, fJ f m * Ξ m ∂ν}
  zero_mem' := ⟨0, 0,
    ⟨locallyIntegrable_zero, by intro f; simp⟩,
    ⟨locallyIntegrable_zero, by intro f; simp⟩, by intro f; simp⟩
  add_mem' := by
    rintro D E ⟨Θ, Ξ, hΘ, hΞ, h⟩ ⟨Ψ, Ω, hΨ, hΩ, h'⟩
    refine ⟨Θ + Ψ, Ξ + Ω, ⟨hΘ.1.add hΨ.1, ?_⟩, ⟨hΞ.1.add hΩ.1, ?_⟩, ?_⟩
    · intro f
      change D.1 f + E.1 f = ∫ x, f x * (Θ x + Ψ x) ∂μ
      rw [hΘ.2 f, hΨ.2 f]
      simpa only [Measure.restrict_univ] using
        (integral_add_densities hΘ.1 hΨ.1 f Set.univ).symm
    · intro f
      change D.2 f + E.2 f = ∫ x, f x * (Ξ x + Ω x) ∂ν
      rw [hΞ.2 f, hΩ.2 f]
      simpa only [Measure.restrict_univ] using
        (integral_add_densities hΞ.1 hΩ.1 f Set.univ).symm
    · intro f
      obtain ⟨g, hg⟩ := exists_refinedConstantTerm_test F r hr S κ hκ f
      have hΘf := h f
      have hΨf := h' f
      rw [show fJ f = (g : H → ℂ) from (funext hg).symm] at hΘf hΨf ⊢
      simp only [Pi.add_apply, integral_add_densities hΘ.1 hΨ.1 f U,
        integral_add_densities hΞ.1 hΩ.1 g W, hΘf, hΨf]
  smul_mem' := by
    rintro a D ⟨Θ, Ξ, hΘ, hΞ, h⟩
    refine ⟨a • Θ, a • Ξ, ⟨hΘ.1.smul a, ?_⟩, ⟨hΞ.1.smul a, ?_⟩, ?_⟩
    · intro f
      change a * D.1 f = ∫ x, f x * (a * Θ x) ∂μ
      simp_rw [hΘ.2 f, mul_left_comm _ a, integral_const_mul]
    · intro f
      change a * D.2 f = ∫ x, f x * (a * Ξ x) ∂ν
      simp_rw [hΞ.2 f, mul_left_comm _ a, integral_const_mul]
    · intro f
      simp_rw [Pi.smul_apply, smul_eq_mul, mul_left_comm _ a, integral_const_mul, h f]

variable (Q : SmoothRep.{0,u,uV} ℂ (BlockShape.Levi (succBlockShape r hr) F.Carrier))
  (hQ : Q.IsAdmissible) (A : Module.End ℂ Q)
  (hA : ∀ m, Q.representation m ∘ₗ A =
    (leviKappaCharacter κ (succBlockShape r hr) m : ℂ) • (A ∘ₗ Q.representation m))

local notation "πJ" => normalizedRefinedJacquetProduct B S Q.representation
local notation "AJ" => kappaRefinedJacquetEnd B S κ hA
local notation "hπJ" => isAdmissible_normalizedRefinedJacquetProduct B S Q.representation hQ
local notation "Dpair" => kappaRefinedJacquetTracePair B S κ μ ν Q hQ A hA

set_option maxHeartbeats 3200000 in
private theorem tracePair_mem_of_irreducible (hκ : Continuous κ) (hirr : Q.IsIrreducible) :
    Dpair ∈ chamberTracePairs F r hr S κ hκ := by
  classical
  by_cases hA₀ : A = 0
  · have hAJ : AJ = 0 := by
      apply LinearMap.ext
      intro x
      obtain ⟨v, rfl⟩ :=
        Jacquet.mk_surjective Q.representation (refinedUnipotent F.Carrier B S) x
      change refinedJacquetMk B S Q.representation (A v) = 0
      rw [hA₀, LinearMap.zero_apply, map_zero]
    have hzero : Dpair = 0 := by
      apply Prod.ext
      · change twistedDistribution μ Q.representation hQ A = 0
        rw [hA₀]
        simpa only [zero_smul] using twistedDistribution_smul μ Q.representation hQ 0 0
      · change twistedDistribution ν πJ hπJ AJ = 0
        rw [hAJ]
        simpa only [zero_smul] using twistedDistribution_smul ν πJ hπJ 0 0
    rw [hzero]
    exact (chamberTracePairs F r hr S κ hκ).zero_mem
  obtain ⟨σ, hσIrr, hσAdm, e, E, a, hE, hConj⟩ :=
    kappaLeviIntertwinerTensor F.Carrier (n + 1) (Nat.succ_pos n) B κ
      Q.representation hQ hirr A hA₀ hA
  let R (i : Fin k) := Rep.of (σ i).representation
  let ξ := FiniteTensor.external (fun i : Fin k => (σ i).representation)
  let B₀ := PiTensorProduct.map E
  let hξ := FiniteTensor.isAdmissible_external _ hσAdm
  let hB₀ := kappaExternalTensor_covariance B κ R E hE
  let ξJ := normalizedRefinedJacquetProduct B S ξ
  let hξJ := isAdmissible_normalizedRefinedJacquetProduct B S ξ hξ
  let BJ := kappaRefinedJacquetEnd B S κ hB₀
  let eJ : (πJ).Equiv ξJ := FiniteTensorFiltration.compCongr
    (RefinedJacquetTensor.normalizedRefinedJacquetCongr F.canonicalTopologicalData B S e)
    (refinedLeviEquiv F.Carrier B S).toMonoidHom
  have hConjJ : eJ.toLinearEquiv.conj AJ = a • BJ := by
    apply LinearMap.ext
    intro x
    obtain ⟨y, rfl⟩ := eJ.toLinearEquiv.surjective x
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply]
    obtain ⟨v, rfl⟩ :=
      Jacquet.mk_surjective Q.representation (refinedUnipotent F.Carrier B S) y
    change refinedJacquetMk B S ξ (e (A v)) = a • refinedJacquetMk B S ξ (B₀ (e v))
    rw [← map_smul]
    congr 1
    have hv := LinearMap.congr_fun hConj (e.toLinearEquiv v)
    rw [LinearEquiv.conj_apply_apply, LinearEquiv.symm_apply_apply, LinearMap.smul_apply] at hv
    simpa only [Representation.Equiv.toLinearEquiv_apply, Representation.Equiv.coe_toIntertwiningMap,
      B₀] using hv
  let ρJ (i : Fin k) := LocalFieldData.normalizedJacquet T (S i) (σ i).representation
  let J (i : Fin k) := kappaNormalizedJacquetEnd (S i) (hE i)
  have hJ (i : Fin k) : IsAdmissible (ρJ i) :=
    FiniteLengthAssembly.isAdmissible_normalizedJacquet F.canonicalTopologicalData
      (S i) (σ i).representation (hσAdm i)
  have hTheta (i : Fin k) : ∃ θ : GeneralLinear (r i + 1) F.Carrier → ℂ,
      IsTwistedCharacterFunction (σ i).representation (hσAdm i) (E i) θ ∧
        ∀ g, IsRegularSemisimple g → ∀ᶠ x in nhds g, θ x = θ g :=
    kappaTwistedCharacterLocalIntegrabilityFromDeterminantPreimage
      determinantPreimageCharacterLocalIntegrability F.Carrier (r i + 1) κ
      (σ i).representation (hσAdm i) (hσIrr i) (E i) (hE i)
  have hXi (i : Fin k) : ∃ ψ : (S i).Levi F.Carrier → ℂ,
      IsTwistedCharacterFunction (ρJ i) (hJ i) (J i) ψ ∧
        ∀ m : (S i).Levi F.Carrier, (∀ j, IsRegularSemisimple (m j)) →
          ∀ᶠ x in nhds m, ψ x = ψ m := by
    have hlen : IsFiniteLength _ (ρJ i).asModule :=
      Parabolic.normalizedJacquetFiniteLength F.canonicalTopologicalData (S i)
        (σ i).representation (hσAdm i)
        (Parabolic.IrreducibleOppositeJacquetFiniteLength.finite_asModule_of_irreducible
          (σ i).representation (hσIrr i))
    exact kappaLeviCharacterFiniteLength F.Carrier (r i + 1) (Nat.succ_pos _) (S i) κ
      (ρJ i) (hJ i) hlen (J i)
      (kappaNormalizedJacquetEnd_covariance (S i) (hE i) (LocalFieldData.leviModulus T (S i)))
  choose Θ hΘ hlocΘ using hTheta
  choose Ξ hΞ hlocΞ using hXi
  obtain ⟨hΘprod, hΞprod, hint⟩ :=
    compactJacquetExternalChamber F r hr S κ R E hE hκ hσAdm hJ hξJ
      Θ Ξ hΘ hΞ hlocΘ hlocΞ
  have hL := (hΘprod.smul a).apply_haar μ
  have hR := (hΞprod.smul a).apply_haar ν
  refine ⟨_, _, ⟨hL.1, ?_⟩, ⟨hR.1, ?_⟩, ?_⟩
  · intro f
    change twistedDistribution μ Q.representation hQ A f = _
    rw [← twistedDistribution_eq_of_equivalent μ hQ hξ e, hConj]
    exact hL.2 f
  · intro f
    change twistedDistribution ν πJ hπJ AJ f = _
    rw [← twistedDistribution_eq_of_equivalent ν hπJ hξJ eJ, hConjJ]
    exact hR.2 f
  · intro f
    simp_rw [mul_left_comm _ a, integral_const_mul]
    exact congrArg (a * ·) (hint f)

/-- The product chamber identity for an admissible finite-length outer Levi
representation, using any densities of its two twisted traces. -/
def CompactJacquetLeviChamberStatement : Prop :=
  Continuous κ → Q.HasFiniteLength →
    ∀ (Θ : M → ℂ) (Ξ : H → ℂ),
      IsTwistedCharacterFunction Q.representation hQ A Θ →
      IsTwistedCharacterFunction πJ hπJ AJ Ξ →
      ∀ f : SchwartzBruhat M, (∫ x in U, f x * Θ x ∂μ) = ∫ m in W, fJ f m * Ξ m ∂ν

set_option maxHeartbeats 1600000 in
theorem compactJacquetLeviChamber :
    CompactJacquetLeviChamberStatement F r hr S κ Q hQ A hA := by
  intro hκ hlen Θ Ξ hΘ hΞ f
  have hmem : Dpair ∈ chamberTracePairs F r hr S κ hκ :=
    kappaRefinedJacquetPairedSpan B S κ μ ν
      (chamberTracePairs F r hr S κ hκ) Q hQ hlen
      (fun C hC hirr _ E hE => tracePair_mem_of_irreducible F r hr S κ C hC E hE hκ hirr)
      A hA
  obtain ⟨Θ', Ξ', hΘ', hΞ', h⟩ := hmem
  have hL := representsTrace_ae_eq (hΘ.apply_haar μ) hΘ'
  have hR := representsTrace_ae_eq (hΞ.apply_haar ν) hΞ'
  calc
    _ = ∫ x in U, f x * Θ' x ∂μ := integral_congr_ae
      ((ae_restrict_of_ae hL).mono fun x hx => congrArg (f x * ·) hx)
    _ = ∫ m in W, fJ f m * Ξ' m ∂ν := h f
    _ = _ := integral_congr_ae
      ((ae_restrict_of_ae hR.symm).mono fun m hm => congrArg (fJ f m * ·) hm)

end Langlands.BaseChange

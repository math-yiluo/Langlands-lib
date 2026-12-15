import Langlands.Covering.KazhdanPatterson.KPTameCyclicHigherRank
import Langlands.BaseChange.CyclicInductionResidueConjugation
import Langlands.BaseChange.ConjugationBoxOrbitalIntegral
import Langlands.BaseChange.AuxiliaryTransferUnit
import Langlands.BaseChange.AuxiliaryRegularElliptic
import Langlands.BaseChange.RankOneCyclicOrbitalGeometry

/-! # Unit matching at rank-one elements with irreducible residual restriction -/

noncomputable section
namespace Langlands.KazhdanPatterson
open BaseChange GeneralLinear MeasureTheory HarmonicAnalysis ValuativeRel JacquetLanglands
open GeneralLinearGroup (integralSubgroup)
open Langlands.QuotientIntegration Langlands.TraceFormula Plancherel _root_.Topology
open BaseChange.ResidueRigidity BaseChange.AuxiliaryTransfer
open private det_mem_unitGroup_of_mem_integral from Langlands.Covering.KazhdanPatterson.KPIntegralUnitNormalization
open scoped Classical

attribute [local instance high] leftQuotientMeasurableSpace
attribute [local instance] leftQuotient_borelSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
  LocalFieldTopology.generalLinear_secondCountableTopology glMeasurableSpace glBorelSpace

local notation "K(" n "," F ")" => integralSubgroup (Fin n) (FML.ringOfIntegers F)

set_option maxHeartbeats 900000 in
private theorem kpUnit_orbit {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} (x : GeneralLinear n F) (hx : x ∈ K(n,F))
    (horb : ∀ g : GeneralLinear n F, g⁻¹ * x * g ∈ K(n,F) →
       ∃ k ∈ K(n,F), k⁻¹ * x * k = g⁻¹ * x * g)
    (ω : GeneralLinear n F →* Circle) (hω : ∀ k ∈ K(n,F), ω k = 1)
    (hc : ∀ k ∈ glCentralizer x, ω k = 1)
    (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (hμ : μ (K(n,F) : Set (GeneralLinear n F)) = 1)
    (τ : Measure (glCentralizer x)) [τ.IsHaarMeasure] [τ.IsMulRightInvariant]
    (ν : Measure (LeftQuotient (glCentralizer x))) (hν : IsCompatible _ μ τ ν) :
    weightedOrbitalIntegral ω x hc ν kpIntegralUnitFunction =
      (1 / τ {t | (t : GeneralLinear n F) ∈ K(n,F)}).toReal • (1 : ℂ) := by
  let U : OpenSubgroup (GeneralLinear n F) := ⟨K(n,F), isOpen_standardMaximalCompact F n⟩
  let B := conjugationBox U.toSubgroup {x}
  have he : weightedOrbitFunction ω x hc kpIntegralUnitFunction =
      weightedOrbitFunction ω x hc (B.indicator fun _ => (1 : ℂ)) := by
    funext q
    induction q using Quotient.inductionOn with
    | h g =>
      rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, kpIntegralUnitFunction]
      have hiff : g⁻¹ * x * g ∈ K(n,F) ↔ g⁻¹ * x * g ∈ B := by
        constructor
        · intro h
          obtain ⟨k, hk, e⟩ := horb g h
          exact ⟨k, hk, x, rfl, e⟩
        · rintro ⟨k, hk, y, hy, he⟩
          obtain rfl : y = x := hy
          rw [← he]
          exact U.mul_mem (U.mul_mem (U.inv_mem hk) hx) hk
      simp only [Set.indicator, hiff]
  have hcl := isClosed_glCentralizer x
  have : LocallyCompactSpace (glCentralizer x) := hcl.locallyCompactSpace
  have : SecondCountableTopology (glCentralizer x) := IsEmbedding.subtypeVal.secondCountableTopology
  have : μ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure μ
  have : τ.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure τ
  have hb := weightedOrbitalIntegral_conjugationBox ω (K := U) (isCompact_standardMaximalCompact F n)
    hω (B := {x}) (by simp) (r := x) rfl hc hcl μ τ ν hν 1
  rw [weightedOrbitalIntegral, he]
  rw [weightedOrbitalIntegral, show μ (U : Set (GeneralLinear n F)) = 1 from hμ] at hb
  exact hb

/-- A unit in rank one whose restriction has irreducible reduction has regular
    restriction and matches the spherical unit for normalized Haar measures. -/
def KPTameCyclicResidueMatch : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {E : Type} [Field E] [Algebra F E] [FiniteDimensional F E]
    [TopologicalSpace E] [ValuativeRel E] [IsNonarchimedeanLocalField E]
    [IsModuleTopology F E] {d : ℕ} {σ : E ≃ₐ[F] E}, IsCyclicAlgebra σ d →
    ∀ (κ : Fˣ →* Circle), κ.ker = LocalClassField.normSubgroup F E →
    (∀ a : Fˣ, valuation F (a : F) = 1 → κ a = 1) →
    ∀ {b : Module.Basis (Fin d) F E} (hb : IsIntegralBasis b) (e₀ : E), valuation E e₀ = 1 →
      σ e₀ = (-1) ^ (1 * (d - 1)) * e₀ →
    ∀ (μG : Measure (GeneralLinear (1 * d) F)) [μG.IsHaarMeasure]
      (μH : Measure (GeneralLinear 1 E)) [μH.IsHaarMeasure],
      μG (K(1 * d,F) : Set (GeneralLinear (1 * d) F)) = 1 →
      μH (K(1,E) : Set (GeneralLinear 1 E)) = 1 →
    ∀ w : Matrix.GeneralLinearGroup (Fin 1) 𝒪[E],
      Irreducible ((hb.restrictionIntegral 1 w.val).map (IsLocalRing.residue 𝒪[F])).charpoly →
      IsRegularSemisimple (restrictionEmbedding b 1 (integralMap w)) ∧
      KappaMatchAt b κ σ e₀ μG μH kpIntegralUnitFunction kpIntegralUnitFunction (integralMap w)

set_option maxHeartbeats 2400000 in
theorem kpTameCyclicResidueMatch : KPTameCyclicResidueMatch := by
  intro F _ _ _ _ _ E _ _ _ _ _ _ _ d σ hσ κ hker hκ b hb e₀ he₀ he μG _ μH _ hG hH w hw
  let x : GeneralLinear 1 E := integralMap w
  let y := restrictionEmbedding b 1 x
  let W := Units.map (hb.restrictionIntegral 1).toMonoidHom w
  have hy : y = integralMap W := restrictionEmbedding_integralMap hb w
  have hreg : IsRegularSemisimple y := by
    rw [hy]
    exact (isRegularElliptic_of_residue (g := integralMap W) (one_ne_zero (α := F))
      (by rw [one_smul]; rfl) hw).1
  refine ⟨hreg, ?_⟩
  have hΔ : inductionTransferFactor b κ σ e₀ x = 1 := by
    have hne : e₀ ≠ 0 := by
      intro h
      rw [h, map_zero] at he₀
      exact zero_ne_one he₀
    obtain ⟨a, ha, hΔ⟩ := exists_inductionTransferFactor_eq hb hσ w (PerfectField.separable_of_irreducible hw) κ hne he
    obtain ⟨hv, -⟩ := valuation_cyclicResultantProduct_eq_one_and_separable hb hσ w (PerfectField.separable_of_irreducible hw)
    have hva : valuation E (algebraMap F E (a : F)) = 1 := by
      rw [ha, map_mul, he₀, hv, mul_one]
    have hu : valuation F (a : F) = 1 := by
      have hm : (a : F) ∈ 𝒪[F] := by
        rw [← hb.algebraMap_mem_iff, Valuation.mem_integer_iff, hva]
      have hi : (a : F)⁻¹ ∈ 𝒪[F] := by
        rw [← hb.algebraMap_mem_iff, Valuation.mem_integer_iff, map_inv₀, map_inv₀, hva, inv_one]
      exact valuation_eq_one_of_isUnit (x := ⟨_, hm⟩) (isUnit_iff_exists_inv.mpr
        ⟨⟨_, hi⟩, Subtype.ext (mul_inv_cancel₀ a.ne_zero)⟩)
    rw [show x = integralMap w from rfl, hΔ, hκ a hu, Circle.coe_one]
  have hx : x ∈ K(1,E) := (mem_range_integralMap_iff x).mp ⟨w, rfl⟩
  have hyK : y ∈ K(1 * d,F) := (mem_range_integralMap_iff y).mp ⟨W, hy.symm⟩
  have : NeZero d := ⟨hσ.pos.ne'⟩
  have ho : ∀ g : GeneralLinear (1 * d) F, g⁻¹ * y * g ∈ K(1 * d,F) →
      ∃ k ∈ K(1 * d,F), k⁻¹ * y * k = g⁻¹ * y * g := by
    rw [hy]
    exact cyclicInductionResidueConjugation W hw
  have hω : ∀ k ∈ K(1 * d,F), (κ.comp determinant) k = 1 := fun k hk =>
    hκ _ ((Valuation.mem_unitGroup_iff _ _ _).mp (det_mem_unitGroup_of_mem_integral hk))
  have hc : ∀ k ∈ glCentralizer y, (κ.comp determinant) k = 1 := fun k hk =>
    kappa_det_eq_one_of_mem_centralizer_restrictionEmbedding b κ hker x hreg hk
  intro τH _ _ τG _ _ νH νG hνH hνG hmap
  have hG' := kpUnit_orbit y hyK ho _ hω hc μG hG τG νG hνG
  have hH' := kpUnit_orbit x hx (fun g _ => ⟨1, Subgroup.one_mem _,
    by rw [rankOne_inv_mul_mul_eq, rankOne_inv_mul_mul_eq]⟩) 1 (fun _ _ => rfl) (fun _ _ => rfl)
      μH hH τH νH hνH
  rw [weightedOrbitalIntegral_one] at hH'
  have hvol : τH {t | (t : GeneralLinear 1 E) ∈ K(1,E)} =
      τG {t | (t : GeneralLinear (1 * d) F) ∈ K(1 * d,F)} := by
    have hm := congrArg (fun μ : Measure (GeneralLinear (1 * d) F) =>
      μ (K(1 * d,F) : Set (GeneralLinear (1 * d) F))) hmap
    have hs : MeasurableSet (K(1 * d,F) : Set (GeneralLinear (1 * d) F)) :=
      (isOpen_standardMaximalCompact F (1 * d)).measurableSet
    have hi : Continuous (restrictionEmbedding b 1) :=
      (isClosedEmbedding_restrictionEmbedding b).continuous
    have hme : Measurable (fun t : glCentralizer x => restrictionEmbedding b 1 (t : GeneralLinear 1 E)) :=
      hi.measurable.comp measurable_subtype_coe
    rw [Measure.map_apply hme hs, Measure.map_apply measurable_subtype_coe hs] at hm
    refine Eq.trans ?_ hm
    apply congrArg τH
    ext t
    change (t.val ∈ K(1,E)) ↔ restrictionEmbedding b 1 t.val ∈ K(1 * d,F)
    rw [GeneralLinearGroup.mem_integralSubgroup, GeneralLinearGroup.mem_integralSubgroup, ← map_inv]
    exact (and_congr (hb.restriction_mem_iff t.val.val) (hb.restriction_mem_iff (t.val⁻¹).val)).symm
  change inductionTransferFactor b κ σ e₀ x * kappaOrbitalIntegral κ y νG kpIntegralUnitFunction =
    orbitalIntegral x νH kpIntegralUnitFunction
  rw [hΔ, one_mul, kappaOrbitalIntegral, dite_eq_left hc, hG', hH', hvol]

end Langlands.KazhdanPatterson

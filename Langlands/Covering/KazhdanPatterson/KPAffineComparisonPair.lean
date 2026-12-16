import Langlands.Covering.KazhdanPatterson.KPAffineMatching
import Langlands.Covering.KazhdanPatterson.KPAffineSplitting
import Langlands.Covering.KazhdanPatterson.KPTraceLocalComparison
import Langlands.Covering.KazhdanPatterson.KPResidualScalarPower
import Langlands.BaseChange.EllipticCharacterCentralProduct
import Langlands.Representation.AffineGeneric.SelectionTest
import Mathlib.NumberTheory.MulChar.Duality

/-! # Auxiliary supercuspidal selection by matching functions -/

noncomputable section
namespace Langlands.KazhdanPatterson
open AffineGeneric GeneralLinear ValuativeRel MeasureTheory HarmonicAnalysis
  JacquetLanglands BaseChange TraceFormula QuotientIntegration Hecke KTheory LocalField
open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open Classification (HasScalarCharacter)
attribute [local instance] trivialCoefficientAction
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] LocalFieldTopology.generalLinear_t2Space
  LocalFieldTopology.generalLinear_locallyCompactSpace LocalFieldTopology.generalLinear_totallyDisconnectedSpace
open private primitive_residue from Langlands.Covering.KazhdanPatterson.KPResidualScalarPower
open private valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one
  residue_natCast_ne_zero_of_valuation_eq_one from Langlands.Covering.KazhdanPatterson.KPCoprimePowerStarSign

section Selection
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {m n : ℕ} [NeZero n]
local notation "G" => GeneralLinear (m+1) F

private theorem exists_residue_character (h : 1 < n) (hζ : (primitiveRoots n F).Nonempty)
    (hn : (n : Residue F) ≠ 0) : ∃ χ : MulChar (Residue F) ℂ, χ ≠ 1 := by
  obtain ⟨z,hz⟩ := primitive_residue hn hζ
  obtain ⟨χ,hχ⟩ := MulChar.exists_apply_ne_one_of_hasEnoughRootsOfUnity (Residue F) ℂ (hz.ne_one h)
  exact ⟨χ, fun e => hχ (by rw [e, MulChar.one_apply (hz.isUnit (NeZero.ne n))])⟩

/-- Selection properties for an auxiliary linear test. -/
def IsKPAuxiliarySelector (n : ℕ) (f : SchwartzBruhat G) : Prop :=
  letI : MeasurableSpace G := borel _
  haveI : BorelSpace G := ⟨rfl⟩
  (∃ x, f x = 1) ∧
  (∀ g, f g ≠ 0 → IsRegularElliptic g ∧ IsRegularElliptic (g ^ n) ∧
    ∀ (μ : Measure G) [μ.IsHaarMeasure]
      (μg : Measure (glCentralizer g)) [μg.IsHaarMeasure] [μg.IsMulRightInvariant]
      (ν : Measure (LeftQuotient (glCentralizer g))),
      IsCompatible (glCentralizer g) μ μg ν → orbitalIntegral g ν f ≠ 0) ∧
  ∀ (W : Type) [AddCommGroup W] [Module ℂ W] (π : Representation ℂ G W) (ha : IsAdmissible π),
    π.IsIrreducible → ∀ ω : Fˣ →* ℂˣ, HasScalarCharacter π scalar ω →
    ∀ (μ : Measure G) [μ.IsHaarMeasure], Character.distribution μ π ha f ≠ 0 →
      IsSupercuspidal π ∧ ∀ a : rootsOfUnity n F, ω a.val = 1

theorem kpAffinePowerTest.selector [CharZero F] [Fintype (rootsOfUnity n F)] [Fintype (Residue F)]
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : Residue F) ≠ 0)
    {ϖ : Fˣ} {ψ : AddChar (Residue F) ℂ} {χ : MulChar (Residue F) ℂ}
    (hϖ : Iwasawa.IsUniformizingElement (valuation F) ϖ) (hψ : ψ ≠ 1) (hχ : χ ≠ 1) :
    IsKPAuxiliarySelector n (kpAffinePowerTest m n ϖ ψ χ) := by
  let : MeasurableSpace G := borel _
  have : BorelSpace G := ⟨rfl⟩
  obtain ⟨hv,hone,_,_,hs⟩ := kpAffinePowerTest_properties hζ hn m ϖ ψ χ hϖ hψ hχ
  refine ⟨hone,hs,?_⟩
  intro W _ _ π ha hi ω hw μ _ hd
  constructor
  · unfold kpAffinePowerTest at hd
    rw [map_smul, map_sum] at hd
    obtain ⟨a,_,ha'⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul hd)
    rw [← map_inv, distribution_leftTranslate_of_scalar μ π ha _ _ (hw _)] at ha'
    have ht := right_ne_zero_of_mul ha'
    unfold kpAffineEllipticTest at ht
    rw [map_smul, map_sum] at ht
    obtain ⟨r,_,hr⟩ := Finset.exists_ne_zero_of_sum_ne_zero (right_ne_zero_of_smul ht)
    rw [map_smul] at hr
    have hr' : ∀ i, r i ≠ 0 := by
      intro i hi'
      have he : ∏ j, χ (r j) = 0 := Finset.prod_eq_zero (Finset.mem_univ i) (by rw [hi', MulChar.map_zero])
      exact hr (by rw [he, zero_smul])
    exact isSupercuspidal_of_distribution_ne_zero hϖ ψ r hψ hr' π ha hi μ (right_ne_zero_of_smul hr)
  · intro a
    let f := kpAffinePowerTest m n ϖ ψ χ
    have he : TestFunction.leftTranslate (scalar a.val) f = f := by
      ext g
      rw [TestFunction.leftTranslate_apply, ← map_inv, show a.val⁻¹ = (a⁻¹).val from rfl]
      exact (hv _).trans (by rw [kpAffine_scalar_pow, ← hv])
    have ht := distribution_leftTranslate_of_scalar μ π ha _ _ (hw a.val) f
    rw [he] at ht
    exact Units.ext (mul_right_cancel₀ hd (ht.symm.trans (one_mul _).symm))
end Selection

/-- At tame places of degree greater than one a single pair of functions
works in either auxiliary role, uniformly in both character parameters. -/
def KPAffineComparisonPairStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] {m n : ℕ} [NeZero n], 1 < n →
    ∀ (hn : (n : F) ≠ 0) (hζ : (primitiveRoots n F).Nonempty)
      (K : CentralTwoCocycle (GeneralLinear (m+1) F) (rootsOfUnity n F))
      (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ),
    H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹ →
    let σ := K.pointwiseMul (determinantTwist H c)
    (∀ t u : Fin (m+1) → Fˣ, σ (diagonalUnits t, diagonalUnits u) = torusPairing H c t u) →
    residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    letI : MeasurableSpace (GeneralLinear (m+1) F) := borel _
    letI : MeasurableSpace σ.Extension := borel _
    ∀ [MeasurableSpace Fˣ] [BorelSpace Fˣ]
      (μ : Measure Fˣ) [μ.IsHaarMeasure],
    ∃ ν : Measure (Subgroup.center σ.Extension), ν.IsHaarMeasure ∧
      ∃ (f : SchwartzBruhat (GeneralLinear (m+1) F)) (ft : SchwartzBruhat σ.Extension),
      IsKPAuxiliarySelector n f ∧ (∃ y, ft y = 1) ∧
      (∀ y, ft y ≠ 0 → IsRegularElliptic (projection σ y)) ∧
      ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)) (ω : Fˣ →* ℂˣ),
      IsOpen (ω.ker : Set Fˣ) → ∀ P Q : Prop,
        ∃ t : KPComparisonPair hn K H c ε μ ν ω P Q, t.f = f ∧ t.ft = ft

theorem kpAffineComparisonPair : KPAffineComparisonPairStatement := by
  intro F _ _ _ _ _ m n _ h hn hζ K H c hH σ hdiag habs D
  let := D.topology
  have := D.isTopologicalGroup
  let : MeasurableSpace (GeneralLinear (m+1) F) := borel _
  let : MeasurableSpace σ.Extension := borel _
  have : BorelSpace σ.Extension := ⟨rfl⟩
  intro _ _ μ _
  classical
  let := Fintype.ofFinite (Residue F)
  let := Fintype.ofFinite (rootsOfUnity n F)
  have hk : (n : Residue F) ≠ 0 := residue_natCast_ne_zero_of_valuation_eq_one
    (valuation_eq_one_of_residueNormalizedAbsoluteValue_eq_one habs)
  have hA (a : rootsOfUnity n F) : a ^ n = 1 := Subtype.ext a.property
  obtain ⟨S,ho,hc,hs,hi,_⟩ := kpAffineSplitting σ D hA hk
  obtain ⟨ϖ,hϖ⟩ := Iwasawa.exists_isUniformizingElement F
  obtain ⟨ψ,hψ⟩ := exists_addChar_ne_one (k := Residue F)
  obtain ⟨χ,hχ⟩ := exists_residue_character h hζ hk
  obtain ⟨ν,hν,hmatch⟩ := kpAffineMatching hn hζ K H c hH hdiag habs D μ
  obtain ⟨_,_,hf,hvf,hr⟩ := kpAffinePowerTest_properties hζ hk m ϖ ψ χ hϖ hψ hχ
  obtain ⟨hone,hft,hvt,hrt⟩ := kpAffineCoverTest F m n _ σ S ho hc D.continuous_projection
    ϖ ψ χ hϖ hψ hχ hA hk hs
  let f := kpAffinePowerTest m n ϖ ψ χ
  let ft := kpAffinePullback S ho hc D.continuous_projection (kpAffineEllipticTest m ϖ ψ χ)
  refine ⟨ν,hν,f,ft,kpAffinePowerTest.selector hζ hk hϖ hψ hχ,hone,
    fun y hy => (hrt y hy).2, ?_⟩
  intro ε ω hω P Q
  refine ⟨⟨f,ft,hmatch S ho hc hs hi ε ω hω ϖ ψ χ hϖ hψ hχ,
    fun _ => ⟨hf,hft⟩, fun _ => ⟨hvf,hvt⟩, fun _ => ⟨?_,?_⟩⟩,rfl,rfl⟩
  · exact fun g hg => Classical.byContradiction fun hne => hg (hr g hne).1.1
  · exact fun g hg => Classical.byContradiction fun hne => hg (hrt g hne).2.1

end Langlands.KazhdanPatterson

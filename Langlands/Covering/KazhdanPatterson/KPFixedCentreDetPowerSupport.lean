import Langlands.Covering.KazhdanPatterson.KPFixedCentreCuspComparison
import Langlands.Covering.KazhdanPatterson.KPFixedCentreFreeTest
import Langlands.BaseChange.EllipticCharacterCentralProduct

/-! # Restricting tests to the determinant power subgroup in one central character -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Langlands.KazhdanPatterson
open GeneralLinear JacquetLanglands KTheory BaseChange
open NormalizedTwoCocycle.Extension (projection inl)
open Classification (HasScalarCharacter)
open HarmonicAnalysis MeasureTheory
open scoped Classical
attribute [local instance] trivialCoefficientAction
open private classPart shiftedPart classRepresentative kpCentralClassTest.parts_sum from
  Langlands.Covering.KazhdanPatterson.KPFixedCentreCentralClasses

section Classes
variable {E A : Type} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    [Group A] [Fintype A] (d : E →* A) (hd : IsLocallyConstant d)
    (ω : Subgroup.center E →* ℂˣ) (f : SchwartzBruhat E)

/-- Shift the classes accessible from the centre, then discard the other classes. -/
def kpCentralKernelTest : SchwartzBruhat E :=
  classPart d hd (kpCentralClassTest d hd ω f) 1

variable [T2Space E] [LocallyCompactSpace E] [TotallyDisconnectedSpace E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsHaarMeasure]
    {V : Type} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ E V) (hρ : IsAdmissible ρ)

/-- The finite sum of shifted tests has the same trace for every admissible
representation with the prescribed central action. -/
theorem kpCentralClassTest.trace (hω : HasScalarCharacter ρ (Subgroup.center E).subtype ω) :
    Character.distribution μ ρ hρ (kpCentralClassTest d hd ω f) =
      Character.distribution μ ρ hρ f := by
  have hs (a : A) : Character.distribution μ ρ hρ (shiftedPart d hd ω f a) =
      Character.distribution μ ρ hρ (classPart d hd f a) := by
    let z := classRepresentative d a
    change Character.distribution μ ρ hρ ((ω z : ℂ) • Hecke.TestFunction.leftTranslate
        z.val⁻¹ (classPart d hd f a)) = _
    rw [map_smul, smul_eq_mul, distribution_leftTranslate_of_scalar μ ρ hρ z.val⁻¹
      (ω z⁻¹ : ℂ) (hω z⁻¹), map_inv, Units.val_inv_eq_inv_val, mul_inv_cancel_left₀ (ω z).ne_zero]
  rw [kpCentralClassTest, map_sum, Finset.sum_congr rfl (fun a _ => hs a), ← map_sum,
    kpCentralClassTest.parts_sum]

end Classes
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {r n : ℕ} [NeZero n]

/-- A single replacement supported on the determinant power subgroup
works simultaneously for the whole genuine irreducible sector. -/
theorem exists_kpDetPowerTest
    (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F)
    (hH : H = hilbertNormResiduePairing hζ ∨ H = (hilbertNormResiduePairing hζ)⁻¹)
    (hr : 0 < r) (c : ℤ)
    (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
    (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F)
    (hψ : ∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) :
    let κ := steinbergKPCocycle hc ψ n hn hA H 0
    let σ := κ.pointwiseMul (determinantTwist H c)
    ∀ D : LocalSplitData (projection σ),
    letI := D.topology
    haveI := D.isTopologicalGroup
    haveI := LocalFieldTopology.t2Space F
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F r
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
    haveI := D.t2Space
    haveI := D.locallyCompactSpace
    haveI := D.totallyDisconnectedSpace
    letI : MeasurableSpace (σ).Extension := borel _
    haveI : BorelSpace (σ).Extension := ⟨rfl⟩
    ∀ (μ : Measure σ.Extension) [μ.IsHaarMeasure] (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (Ω : Subgroup.center σ.Extension →* ℂˣ) (f : SchwartzBruhat σ.Extension),
    ∃ g : SchwartzBruhat σ.Extension, (∀ y, g y ≠ 0 → y ∈ determinantPowerPreimage σ n) ∧
      ∀ {V : Type} [AddCommGroup V] [Module ℂ V]
        (ρ : Representation ℂ σ.Extension V) (ha : IsAdmissible ρ),
        ρ.IsIrreducible → (∀ a v, ρ (inl σ a) v = (ε.val a : ℂ) • v) →
        HasScalarCharacter ρ (Subgroup.center σ.Extension).subtype Ω →
        Character.distribution μ ρ ha g = Character.distribution μ ρ ha f := by
  intro κ σ D
  let := D.topology
  have := D.isTopologicalGroup
  have := LocalFieldTopology.t2Space F
  have := LocalFieldTopology.generalLinear_t2Space F r
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F r
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F r
  have := LocalFieldTopology.generalLinear_secondCountableTopology F r
  have := D.t2Space
  have := D.locallyCompactSpace
  have := D.totallyDisconnectedSpace
  let : MeasurableSpace (σ).Extension := borel _
  have : BorelSpace (σ).Extension := ⟨rfl⟩
  intro μ _ ε Ω f
  let P := (powMonoidHom (α := Fˣ) n).range
  have : P.FiniteIndex := GaloisCohomology.Local.finiteIndex_range_powMonoidHom hn
  let := Fintype.ofFinite (Fˣ ⧸ P)
  let d := kpCoverDetClass σ
  have hd : IsLocallyConstant d := isLocallyConstant_kpCoverDetClass σ D hn
  let u := kpCentralClassTest d hd Ω f
  let g := kpCentralKernelTest d hd Ω f
  have hg (y) : g y = if d y = 1 then u y else 0 := by
    by_cases h : d y = 1 <;> simp [g,kpCentralKernelTest,classPart,h,u]
  refine ⟨g, ?_, ?_⟩
  · intro y hy
    exact (kpCoverDetClass_eq_one σ _).mp (by by_contra h; exact hy ((hg y).trans (ite_eq_right h)))
  intro V _ _ ρ ha hi hε hΩ
  refine Eq.trans ?_ (kpCentralClassTest.trace d hd Ω f μ ρ ha hΩ)
  obtain ⟨Θ,hΘ,hval,_⟩ := kpCharacterLocalIntegrability F n hζ hn hA H hH r hr c hc ψ hψ D V ρ ha hi
  rw [(hΘ μ).2 g, (hΘ μ).2 u]
  apply integral_congr_ae
  filter_upwards [ae_regularSemisimple_projection σ D hn μ] with y hy
  by_cases hgood : IsGoodCoverElement (projection σ) y
  · suffices g y = u y by rw [this]
    rw [hg]
    by_cases h : d y = 1
    · exact ite_eq_left h
    rw [ite_eq_right h]
    obtain ⟨z,x,hx,_⟩ := kpGoodRegularSupport F n hζ hn hA H hH r hr c hc ψ hψ y hy hgood
    let w := z.val⁻¹ * y
    have hw : d w = 1 := by
      apply (kpCoverDetClass_eq_one σ w).mpr
      change projection σ w ∈ determinantPowerSubgroup n r F
      dsimp only [w]
      rw [map_mul, map_inv, hx, inv_mul_cancel_left,
        mem_determinantPowerSubgroup, map_pow]
      exact ⟨_,rfl⟩
    have hzw : z.val * w = y := mul_inv_cancel_left _ _
    have hz : d z.val ≠ 1 := by
      intro he
      exact h (by rw [← hzw, map_mul, hw, he]; exact mul_one (1 : Fˣ ⧸ P))
    exact (hzw ▸ kpCentralClassTest.supported d hd Ω f hw z hz : u y = 0).symm
  rw [hasCharacterValue_eq_zero_of_not_good ε hε (hval y hy) hgood, mul_zero, mul_zero]

end Langlands.KazhdanPatterson

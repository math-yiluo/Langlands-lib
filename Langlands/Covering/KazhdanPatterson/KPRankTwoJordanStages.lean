import Langlands.Covering.KazhdanPatterson.KPRankTwoJordanUnfolding
import Langlands.Covering.KazhdanPatterson.KPRankTwoSplitDiagonalMeasures
import Langlands.Covering.KazhdanPatterson.KPRankTwoClassExhaustion

noncomputable section
open MeasureTheory MeasureTheory.Measure Set
open scoped Classical CompactlySupported
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Langlands.KazhdanPatterson.RankTwoMoments
open Langlands.Global Langlands.QuotientIntegration Langlands.TraceFormula
open private exists_isCompatible_count_inf from Langlands.TraceFormula.TwistedGeometricSide
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

variable {G A : Type} [Group G] [Group A] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] {Γ Z : Subgroup G} {μ : Measure G}
    (m : CommonCentralizerMeasures Γ Z μ)

/-- The orbital integral times the volume of the rational centralizer quotient. -/
def CommonCentralizerMeasures.orbitalTerm (w : LeftQuotient Z → ℂ) : ℂ :=
  (m.rational univ).toReal * ∫ q, w q ∂m.orbital

variable [T2Space G] [LocallyCompactSpace G] [SecondCountableTopology G]
    [μ.IsHaarMeasure] [μ.IsMulRightInvariant] [DiscreteTopology Γ]
    {ν : Measure (LeftQuotient Γ)} (hν : IsCompatible Γ μ Measure.count ν)
    (hfin : m.rational univ ≠ ⊤) {ι : A →* G} (hi : Function.Injective ι) (hΓ : ι.range = Γ)

include hν hfin hi hΓ

/-- If the windowed conjugation test factors through the full centralizer,
only its orbital integral and the mass of the rational centralizer quotient remain. -/
theorem CommonCentralizerMeasures.projectedClassPeriod_eq {E : Type} [Group E]
    [TopologicalSpace E] [IsTopologicalGroup E]
    {p : E →* G} (ho : IsOpenQuotientMap p) (hz : p.ker ≤ Subgroup.center E)
    {σ : A →* E} (hp : ∀ x, p (σ x) = ι x)
    (δ : A) (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * ι δ * g = ι δ) (u : C_c(E, ℂ))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) (w : LeftQuotient Z → ℂ)
    (hw : ∀ g, w (leftQuotientMap Z g) =
      cutoffConjugator Γ C (u ∘ liftedConjugate p ho.surjective (σ δ)) g) :
    Integrable w m.orbital ∧
    projectedClassPeriod Γ p ho.surjective σ ν u C (ConjClasses.mk δ) = m.orbitalTerm w := by
  have hc : IsClosed (Z : Set G) := by
    rw [show (Z : Set G) = {g | g⁻¹ * ι δ * g = ι δ} from Set.ext hZ]
    exact isClosed_eq ((continuous_inv.mul continuous_const).mul continuous_id) continuous_const
  have hd := SetLike.isDiscrete_iff_discreteTopology.mpr ‹DiscreteTopology Γ›
  let L := Γ ⊓ Z
  let : DiscreteTopology L := SetLike.isDiscrete_iff_discreteTopology.mp (hd.mono inf_le_left)
  let := leftQuotient_t2Space Γ Subgroup.isClosed_of_discreteTopology
  let := m.rightInvariant
  let := m.finiteOnCompacts
  have hsub : ∀ z : Z, z ∈ Γ.subgroupOf Z ↔ z.val ∈ L :=
    fun z => ⟨fun h => ⟨h,z.property⟩,fun h => h.1⟩
  obtain ⟨νL,hνL⟩ := exists_isCompatible_count_inf μ Γ Z
  let v := u ∘ liftedConjugate p ho.surjective (σ δ)
  let V := cutoffConjugator Γ C v
  have hm : Measurable V :=
    (u.continuous.comp (continuous_liftedConjugate ho.surjective hz ho (σ δ))).measurable.indicator
      (hC.measurableSet.preimage (LeftCosetSpace.continuous_mk Γ).measurable)
  have hinv : ∀ z : Z, ∀ g, V (z.val * g) = V g := by
    intro z g
    exact (hw _).symm.trans ((congrArg w (LeftCosetSpace.mk_subgroup_mul Z z g)).trans (hw g))
  have he : descend Z V hinv = w := by
    funext q
    obtain ⟨g,rfl⟩ := Quotient.exists_rep q
    exact (hw g).symm
  have heL : cutoffConjugatorOnQuotient Γ L C v =
      descend L V (descend_invariant_of_le inf_le_right hinv) :=
    funext fun q => congrArg (descend L V (descend_invariant_of_le inf_le_right hinv)) (Quotient.out_eq q)
  obtain ⟨hint,heq⟩ := projectedClassPeriod_unfold ho hz hi hΓ hp hd hν hνL δ hZ u hC
  rw [heL] at hint heq
  rw [hνL.integrable_descend_iff_of_le hc inf_le_right hsub m.orbital_compatible
    m.rational_compatible hfin V hm hinv,he] at hint
  rw [hνL.integral_descend_eq_smul_of_le hc inf_le_right hsub m.orbital_compatible
    m.rational_compatible hfin V hm hinv,he,Complex.real_smul] at heq
  exact ⟨hint,heq⟩

/-- Specialization to ordinary conjugacy classes by the identity projection. -/
theorem CommonCentralizerMeasures.rationalClassPeriod_eq
    (δ : A) (hZ : ∀ g, g ∈ Z ↔ g⁻¹ * ι δ * g = ι δ) (u : C_c(G, ℂ))
    {C : Set (LeftQuotient Γ)} (hC : IsCompact C) (w : LeftQuotient Z → ℂ)
    (hw : ∀ g, w (leftQuotientMap Z g) =
      cutoffConjugator Γ C (fun x => u (x⁻¹ * ι δ * x)) g) :
    Integrable w m.orbital ∧ rationalClassPeriod Γ ι ν u C (ConjClasses.mk δ) = m.orbitalTerm w := by
  have ho : IsOpenQuotientMap (MonoidHom.id G) := IsOpenQuotientMap.id
  have hz : (MonoidHom.id G).ker ≤ Subgroup.center G := by simp
  have idlift (x : G) : Function.surjInv ho.surjective x = x := Function.surjInv_eq ho.surjective x
  have he := m.projectedClassPeriod_eq hν hfin hi hΓ ho hz (σ := ι) (fun _ => rfl) δ hZ u hC w
  simp only [projectedClassPeriod,projectedClassKernel,liftedConjugate,idlift,Function.comp_def] at he
  exact he hw

end Langlands.KazhdanPatterson.RankTwoMoments

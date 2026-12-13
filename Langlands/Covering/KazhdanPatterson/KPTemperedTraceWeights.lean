import Langlands.Covering.KazhdanPatterson.KPDensitySpectralReduction
import Langlands.Representation.Induction.UnitaryTwistTraceContinuation
import Langlands.Representation.Character.WeightedTest
import Langlands.Representation.Category.CentralCharacterRegularity
import Langlands.Representation.Twist.UnitaryModCenterProof
import Langlands.Representation.Twist.SubquotientProof
import Langlands.Representation.Classification.LeviDiscreteSeriesTemperedProof
import Langlands.Representation.Classification.TemperedModCenterHaarProof
import Langlands.Representation.MatrixCoefficient.SmoothSquareIntegrability
import Langlands.HarmonicAnalysis.SchwartzBruhatBoxDecomposition

/-! # Tempered trace vanishing under locally constant abelian weights -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis

section Weights

variable {X A : Type*} [TopologicalSpace X] {p : X → A}

/-- Weight a test by a function on the values of a locally constant map. -/
def abelianWeight (hp : IsLocallyConstant p) (w : A → ℂ) (f : SchwartzBruhat X) :
    SchwartzBruhat X :=
  ⟨fun x => w (p x) * f x, (hp.comp w).comp₂ f.locallyConstant (· * ·),
    f.hasCompactSupport.mul_left⟩

/-- A distribution on a weighted test depends on finitely many values of the weight. -/
theorem exists_abelianWeight_coefficients (hp : IsLocallyConstant p) (f : SchwartzBruhat X)
    (D : Distribution X) : ∃ c : A →₀ ℂ, ∀ w : A → ℂ,
      D (abelianWeight hp w f) = Finsupp.linearCombination ℂ w c := by
  classical
  let K := tsupport (f : X → ℂ)
  have : CompactSpace K := isCompact_iff_compactSpace.mp f.hasCompactSupport
  let S := (hp.comp_continuous (continuous_subtype_val (p := (· ∈ K)))).range_finite.toFinset
  let t (a : A) := SchwartzBruhat.cutoff (hp.isClopen_fiber a) f
  refine ⟨∑ a ∈ S, Finsupp.single a (D (t a)), fun w => ?_⟩
  have he : abelianWeight hp w f = ∑ a ∈ S, w a • t a := by
    apply Subtype.ext
    funext x
    rw [Submodule.coe_sum, Finset.sum_apply]
    change w (p x) * f x = ∑ a ∈ S, w a * {y | p y = a}.indicator f x
    by_cases hx : f x = 0
    · simp [Set.indicator, hx]
    have hmem : p x ∈ S := by
      unfold S
      rw [Set.Finite.mem_toFinset]
      exact ⟨⟨x, subset_tsupport _ hx⟩, rfl⟩
    rw [Finset.sum_eq_single_of_mem (p x) hmem]
    · simp
    · intro a _ ha
      simp [Set.indicator, Ne.symm ha]
  rw [he, map_sum, map_sum]
  exact Finset.sum_congr rfl fun a _ => by simp [mul_comm]

end Weights

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {μ : Measure G} [μ.IsHaarMeasure]
  {f : SchwartzBruhat G}

/-- Tempered trace vanishing persists under arbitrary weights through a locally
constant homomorphism to an abelian group. -/
theorem KPTemperedTraceVanishing.weight (ht : KPTemperedTraceVanishing μ f)
    {A : Type*} [CommGroup A] (p : G →* A) (hp : IsLocallyConstant (p : G → A))
    (w : A → ℂ) : KPTemperedTraceVanishing μ (abelianWeight hp w f) := by
  let Q := G ⧸ Subgroup.center G
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  intro V _ _ π hπ hi htemp
  obtain ⟨c, hc⟩ := exists_abelianWeight_coefficients hp f (Character.distribution μ π hπ)
  rw [hc]
  refine Induction.linearCombination_eq_zero_of_unitary id c ?_ w
  intro u
  let χ := Circle.toUnits.comp (u.comp p)
  have hχ : IsLocallyConstant (χ : G → ℂˣ) := hp.comp (fun a => Circle.toUnits (u a))
  have ho : IsOpen (χ.ker : Set G) := (hχ.isClopen_fiber 1).isOpen
  have ha := (isAdmissible_twist_iff χ π ho).mpr hπ
  rw [← hc]
  exact (Character.distribution_twist_weightedTest μ π hπ χ (hχ.comp Units.val) ha f).symm.trans
    (ht V (twist χ π) ha ((isIrreducible_twist_iff χ π).mpr hi)
      (fun ν _ => isTemperedModCenter_unitaryTwist χ ho (fun g => Circle.norm_coe _) ν (htemp ν)))

variable {V : Type} [AddCommGroup V] [Module ℂ V]

/-- Irreducibles that become tempered by a smooth character twist also have
zero trace on the test. -/
theorem KPTemperedTraceVanishing.essentiallyTempered (ht : KPTemperedTraceVanishing μ f)
    (π : Representation ℂ G V) (hπ : IsAdmissible π) (hi : π.IsIrreducible)
    (χ : G →* ℂˣ) (ho : IsOpen (χ.ker : Set G))
    (htemp : let Q := G ⧸ Subgroup.center G
             letI : MeasurableSpace Q := borel Q
             ∀ (ν : Measure Q) [ν.IsHaarMeasure], IsTemperedModCenter (twist χ π) ν) :
    Character.distribution μ π hπ f = 0 := by
  have hl := isLocallyConstant_of_isOpen_character_ker χ ho
  have ha := (isAdmissible_twist_iff χ π ho).mpr hπ
  have hb : IsAdmissible (twist χ⁻¹ (twist χ π)) := by rwa [twist_inv_twist]
  have he := Character.distribution_twist_weightedTest μ (twist χ π) ha χ⁻¹
    (hl.comp (fun z => (z⁻¹ : ℂˣ).val)) hb f
  have hz := ht.weight χ hl (fun z => (z⁻¹ : ℂˣ).val) V (twist χ π) ha
    ((isIrreducible_twist_iff χ π).mpr hi) htemp
  simpa only [twist_inv_twist] using he.trans hz

/-- Essential square integrability for a single Haar normalization suffices. -/
theorem KPTemperedTraceVanishing.essentiallySquareIntegrable [SecondCountableTopology G]
    (ht : KPTemperedTraceVanishing μ f) (π : SmoothRep.{0,0,0} ℂ G)
    (ha : π.IsAdmissible) (hi : π.IsIrreducible)
    (hs : let Q := G ⧸ Subgroup.center G
          letI : MeasurableSpace Q := borel Q
          haveI : BorelSpace Q := ⟨rfl⟩
          π.IsEssentiallySquareIntegrableModuloCenter (Measure.haar : Measure Q)) :
    Character.distribution μ π.representation ha f = 0 := by
  let Q := G ⧸ Subgroup.center G
  let : MeasurableSpace Q := borel Q
  have : BorelSpace Q := ⟨rfl⟩
  obtain ⟨χ, ho, hs⟩ := hs
  refine ht.essentiallyTempered π.representation ha hi χ ho ?_
  intro _ ν _
  apply (isTemperedModCenter_iff_haar (twist χ π.representation) Measure.haar ν).mp
  exact isTemperedModCenter_of_squareIntegrable _
    ⟨(isAdmissible_twist_iff χ _ ho).mpr ha, hs⟩

end Langlands.KazhdanPatterson

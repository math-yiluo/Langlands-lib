import Langlands.Endoscopy.Generic.OrbitSymmetry
import Langlands.Group.GL.LocalFieldTopology
import Langlands.HarmonicAnalysis.Distribution.HomogeneousVanishingProof
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.JacquetLanglands.LocalCharacter

/-! # An involution preserving a regular orbit preserves its measure -/

noncomputable section
open scoped Topology
namespace Langlands.Endoscopy.Generic
open Tempered MeasureTheory HarmonicAnalysis HarmonicAnalysis.Distribution Filter MulAction
open TopologicalSpace Set JacquetLanglands

section
variable {G : Type*} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
    [LocallyCompactSpace G] [SigmaCompactSpace G]
    {X : Type*} [TopologicalSpace X] [T2Space X] [LocallyCompactSpace X]
    [TotallyDisconnectedSpace X] [SecondCountableTopology X] [MeasurableSpace X] [BorelSpace X]

/-- On a totally disconnected, locally compact, second countable Hausdorff
space, a measure finite on compact sets whose distribution is fixed by
pushforward along a homeomorphism `σ` is itself fixed by `σ`. Compact clopen
sets form a π-system generating the Borel sets, and their indicators are
tests. -/
private theorem measure_eq_from_tests (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (σ : X ≃ₜ X) (h : pushforward σ (ofMeasure ν) = ofMeasure ν) : ν.map σ = ν := by
  let B : Set (Set X) := {C | IsCompact C ∧ IsClopen C}
  have hB : IsTopologicalBasis B := isTopologicalBasis_of_isOpen_of_nhds (fun _ hc => hc.2.2)
    (fun _ _ hx hu => by
      obtain ⟨C, hCc, hC, hxC, hCU⟩ := exists_isCompact_isClopen_subset hu hx
      exact ⟨C, ⟨hCc, hC⟩, hxC, hCU⟩)
  have hπ : IsPiSystem B := fun _ hs _ ht _ => ⟨hs.1.inter_right ht.2.1, hs.2.inter ht.2⟩
  have hgen : ‹MeasurableSpace X› = MeasurableSpace.generateFrom B :=
    (BorelSpace.measurable_eq (α := X)).trans hB.borel_eq_generateFrom
  choose U hu using fun x : X => hB.mem_nhds_iff.mp (univ_mem : univ ∈ 𝓝 x)
  obtain ⟨s, hs, hcov⟩ := countable_cover_nhds (f := U)
    (fun x => (hu x).1.2.2.mem_nhds (hu x).2.1)
  symm
  refine Measure.ext_of_generateFrom_of_cover_subset hgen hπ (T := U '' s)
    (by rintro _ ⟨x, _, rfl⟩; exact (hu x).1) (hs.image U) (by rw [sUnion_image]; exact hcov)
    (by rintro _ ⟨x, _, rfl⟩; exact ((hu x).1.1.measure_lt_top).ne) ?_
  rintro C ⟨hc, ho⟩
  let φ := Hecke.TestFunction.characteristic ho hc
  have he := DFunLike.congr_fun h φ
  change (∫ x, φ (σ x) ∂ν) = ∫ x, φ x ∂ν at he
  change (∫ x, C.indicator (fun _ => (1 : ℂ)) (σ x) ∂ν) =
    ∫ x, C.indicator (fun _ => (1 : ℂ)) x ∂ν at he
  simp only [← Set.indicator_comp_right, Function.comp_def, integral_indicator ho.2.measurableSet,
    integral_indicator (ho.2.preimage σ.continuous).measurableSet, integral_const] at he
  rw [Measure.map_apply σ.continuous.measurable ho.2.measurableSet]
  exact (ENNReal.toReal_eq_toReal_iff' hc.measure_lt_top.ne
    (σ.isCompact_preimage.mpr hc).measure_lt_top.ne).mp (by simpa [Measure.real] using he.symm)

/-- On a totally disconnected, second countable, locally compact Hausdorff
homogeneous space of a σ-compact, locally compact nonarchimedean group, an
involutive homeomorphism intertwining the action with its twist by
a group automorphism preserves every invariant measure finite on compact
sets. -/
private theorem measure_involution [MulAction G X] [ContinuousSMul G X] [IsPretransitive G X]
    (ν : Measure X) [IsFiniteMeasureOnCompacts ν]
    (hi : ∀ g : G, MeasurePreserving (fun u : X => g • u) ν ν)
    (σ : X ≃ₜ X) (hσ : Function.Involutive σ) (c : G ≃ₜ* G)
    (he : ∀ (g : G) x, σ (g • x) = c g • σ x) : MeasurePreserving σ ν ν := by
  let D := ofMeasure ν
  have hD (g : G) : pushforward (Homeomorph.smul g) D = D := by
    ext f
    exact (hi g).integral_comp (Homeomorph.smul g : X ≃ₜ X).toMeasurableEquiv.measurableEmbedding f
  have hD' (g : G) : pushforward (Homeomorph.smul g) (pushforward σ D) = pushforward σ D := by
    ext f
    have hh := DFunLike.congr_fun (hD (c.symm g)) (Hecke.TestFunction.pullback σ f)
    refine Eq.trans (congrArg D ?_) hh
    ext x
    change f (g • σ x) = f (σ (c.symm g • x))
    rw [he, c.apply_symm_apply]
  have hanti : pushforward σ (pushforward σ D) = D := by
    ext f
    apply congrArg D
    ext x
    exact congrArg f (hσ x)
  have hz := homogeneousAntiInvariantVanishing G X σ (pushforward σ D - D)
    (fun g => by rw [map_sub, hD', hD]) (by rw [map_sub, hanti, neg_sub])
  exact ⟨σ.continuous.measurable, measure_eq_from_tests ν σ (sub_eq_zero.mp hz)⟩
end

/-- A continuous linear involution intertwining the action with its twist by
`c`, compatible with the chart and the pairing and mapping each regular
representative into its own orbit, gives the symmetry `A.Symmetry c` when
the regular distributions are integrals over invariant orbital measures. -/
theorem orbitSymmetry : OrbitSymmetryStatement := by
  intro F _ _ _ _ _ ψ G _ _ _ _ _ _ _ _ _ μ _ I π O _ A c E hc hE he hβ hact horb hm
  refine ⟨E, he, hβ, fun r f => ?_⟩
  obtain ⟨hlc, hsc, ν, hcomp, hi, hν⟩ := hm r
  let := t2Space_of_finiteDimensional F A.Y
  let := IsModuleTopology.isTopologicalAddGroup F A.Y
  let := LocalFieldTopology.totallyDisconnectedSpace F
  let b := (Module.finBasis F A.Y).equivFun
  let e : A.Y ≃ₜ (Fin (Module.finrank F A.Y) → F) :=
    ⟨b.toEquiv, IsModuleTopology.continuous_of_linearMap b.toLinearMap,
      IsModuleTopology.continuous_of_linearMap b.symm.toLinearMap⟩
  have : TotallyDisconnectedSpace A.Y :=
    e.isEmbedding.isTotallyDisconnected_range.mp (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  let W := orbit G (A.x r)
  let u : W → W := fun x => ⟨E x.val, by
    obtain ⟨g, hg⟩ := x.property
    rw [← hg, hact]
    obtain ⟨a, ha⟩ := horb r
    exact ⟨c g * a, (mul_smul (c g) a (A.x r)).trans (congrArg (c g • ·) ha)⟩⟩
  have hu : Function.Involutive u := fun x => Subtype.ext (hE x.val)
  have hcont : Continuous u := (E.continuous.comp continuous_subtype_val).subtype_mk _
  let σ : W ≃ₜ W := ⟨⟨u, u, hu, hu⟩, hcont, hcont⟩
  have : ContinuousSMul G W :=
    ⟨(continuous_fst.smul (continuous_subtype_val.comp continuous_snd)).subtype_mk _⟩
  have hp := measure_involution ν hi σ hu c (fun g x => Subtype.ext (hact g x.val))
  rw [hν, hν]
  have hE' : E.symm = E := by
    ext x
    exact E.injective (by rw [E.apply_symm_apply, hE])
  rw [hE']
  exact hp.integral_comp σ.toMeasurableEquiv.measurableEmbedding (fun x : W => f x.val)

end Langlands.Endoscopy.Generic

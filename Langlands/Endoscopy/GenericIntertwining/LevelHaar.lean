import Langlands.Endoscopy.GenericIntertwining.IntrinsicEntries

/-! # Intrinsic normalization by the mass of the integral level -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel
open Langlands.AlgebraicGeometry.PointTopology Langlands.GroupScheme

namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalTable SignedPermutation Induction MeasureTheory HarmonicAnalysis.SmoothWeakIntegral

universe u v

namespace RationalWeyl

open Plancherel.DynamicOppositeStandardIntertwining Plancherel.DynamicCommonLeviComposition

set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

attribute [local instance]
  dynamicOppositeStandardIntertwiningIsAffine
  dynamicOppositeStandardIntertwiningTopologicalSpace
  dynamicOppositeStandardIntertwiningT2Space
  dynamicOppositeStandardIntertwiningIsTopologicalGroup
  dynamicOppositeStandardIntertwiningT2Space2
  dynamicOppositeStandardIntertwiningLocallyCompactSpace
  dynamicOppositeStandardIntertwiningNonarchimedeanGroup

variable {k : Type u} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]
    {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

local notation "Γ" => RationalPoint k G.X
open Plancherel.StandardIntertwining.CommonLeviSplitting

variable {S : CommGroupScheme (Spec (CommRingCat.of k))} {i : S.toGrp ⟶ G}
    {χ ψ ξ : (Gm (Spec (CommRingCat.of k))).toGrp ⟶ G}

variable {K : OpenSubgroup (RationalPoint k G.X)} {m : ℕ}
    {a : Lift (datum χ) (datum ψ)} {b : Lift (datum ψ) (datum ξ)}
    {w : Lift (datum χ) (datum ξ)}


open HarmonicAnalysis MeasureTheory.Measure

attribute [local instance] pointCountable pointMeasurable pointBorel
local instance levelFieldCountable : SecondCountableTopology k :=
  Aubert.General.localField_secondCountableTopology k

variable [MeasurableSpace k] [BorelSpace k] {V : Type v} [AddCommGroup V] [Module ℂ V]

/-- The Haar normalization determined by one scalar measure and the dimension
of the actual inversion subgroup. -/
def LevelMass (a : Lift (datum χ) (datum ψ)) (K : OpenSubgroup Γ)
    (μ₀ : AdditiveHaarMeasure k) (η₀ : Measure (complement a)) : Prop :=
  η₀ (inversionLevel a K) = μ₀.measure (𝒪[k] : Set k) ^ inversionDimension a

namespace EntryChart

variable {μ₀ : AdditiveHaarMeasure k} {n : Root m → ℕ} {I : Finset (Root m)}
    (c : EntryChart (RootEntries.integral μ₀ n) I a K)

omit [BorelSpace k] [LocallyOfFiniteType G.X.hom] in
private theorem level_preimage : c.chart.param ⁻¹' inversionLevel a K =
    Set.univ.pi (fun _ => (𝒪[k] : Set k)) := by
  ext x
  rw [Set.mem_preimage, Set.mem_univ_pi]
  exact c.level x

omit [MeasurableSpace k] [BorelSpace k] [LocallyOfFiniteType G.X.hom] in
private theorem level_open (a : Lift (datum χ) (datum ψ)) (K : OpenSubgroup Γ) :
    IsOpen (inversionLevel a K) :=
  K.isOpen.preimage (continuous_subtype_val.comp continuous_subtype_val)

omit [LocallyOfFiniteType G.X.hom] in
/-- The compact test in the homogeneous product has the scalar mass raised
to the number of coordinates, including dimension zero. -/
theorem level_mass (hn : ∑ r ∈ I, n r = inversionDimension a) :
    LevelMass a K μ₀ c.chart.measure := by
  have hcard : Fintype.card ((RootEntries.integral μ₀ n).Slot I) = inversionDimension a := by
    rw [Fintype.card_sigma]
    simp only [Fintype.card_fin]
    rw [Finset.sum_coe_sort (f := fun r => (RootEntries.integral μ₀ n).count r)]
    exact hn
  unfold LevelMass RootEntries.Triangular.measure
  rw [Measure.map_apply c.chart.param.measurable (level_open a K).measurableSet,
    c.level_preimage, RootEntries.volume, Measure.pi_pi, Finset.prod_const, Finset.card_univ,
    hcard]
  rfl

/-- Any Haar measure with this mass gives exactly the same measure on the
inversion subgroup as the scalar-entry chart. -/
theorem measure_eq (hn : ∑ r ∈ I, n r = inversionDimension a)
    (η₀ : Measure (complement a)) [η₀.IsHaarMeasure] (hη₀ : LevelMass a K μ₀ η₀) :
    c.chart.measure = η₀ := by
  let : LocallyCompactSpace (complement a) := c.chart.param.symm.isClosedEmbedding.locallyCompactSpace
  let : SecondCountableTopology (complement a) := c.chart.param.symm.isEmbedding.secondCountableTopology
  have ho := level_open a K
  have hc : IsCompact (inversionLevel a K) := by
    rw [← Set.image_preimage_eq (inversionLevel a K) c.chart.param.surjective, c.level_preimage]
    exact (isCompact_univ_pi fun _ => IsNonarchimedeanLocalField.isCompact_closedBall k 1).image
      c.chart.param.continuous
  have hi : (interior (inversionLevel a K)).Nonempty := by
    rw [ho.interior_eq]
    exact ⟨1, K.one_mem⟩
  let B : TopologicalSpace.PositiveCompacts (complement a) := ⟨⟨_,hc⟩,hi⟩
  have : c.chart.measure.IsHaarMeasure := c.chart.haar
  have he : c.chart.measure B = η₀ B := (c.level_mass hn).trans hη₀.symm
  exact (haarMeasure_unique _ B).trans ((congrArg (fun z => z • haarMeasure B) he).trans
    (haarMeasure_unique η₀ B).symm)

end EntryChart

namespace CompactModel.IntegralLift

variable {C : CompactModel i}

/-- Recognize the analytic scalar formula using any Haar measure with the correct
mass at the compact level, independently of the coordinates that constructed it. -/
theorem integrates_iff_radical (T : C.IntegralLift) (a : Lift (datum χ) (datum ψ))
    (hχ : OnTorus i (moved χ a.rep)) (hψ : OnTorus i ψ) (μ₀ : AdditiveHaarMeasure k)
    (π : Representation ℂ (datum χ).M V)
    (J : ((datum χ).ind π).IntertwiningMap ((datum ψ).ind (a.act π)))
    (η₀ : Measure (complement a)) [η₀.IsHaarMeasure] (hη₀ : LevelMass a C.K μ₀ η₀) :
    T.Integrates a hχ hψ μ₀ π J ↔ a.RadicalIntegral π η₀ J := by
  let I : Finset (Root 1) := {Sum.inr 0}
  let n : Root 1 → ℕ := fun _ => inversionDimension a
  have hn : ∑ j ∈ I, n j = inversionDimension a := by simp [I, n]
  let c := T.countedEntries a hχ hψ μ₀ n I hn
  rw [← T.countedEntries_iff a hχ hψ μ₀ n I hn, ← c.measure_eq hn η₀ hη₀]
  apply forall_congr'
  intro f
  apply forall_congr'
  intro g
  exact (hasIntegral_map_equiv_iff (ρ := π) c.chart.param.toMeasurableEquiv
    ((RootEntries.integral μ₀ n).volume I)
    (fun x : complement a => (datum χ).eval π f
      (a.rep⁻¹ * ((x : (datum ψ).N) : Γ) * g)) _).symm

end CompactModel.IntegralLift
end RationalWeyl
end Langlands.Endoscopy.GenericIntertwining

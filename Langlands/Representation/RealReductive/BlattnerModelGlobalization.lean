import Langlands.Representation.RealReductive.IntegralBlattnerConstructionStatement
import Langlands.Representation.RealReductive.CompactCartanIntegralCoverStatement
import Langlands.Representation.RealReductive.BlattnerModelDescentStatement
import Langlands.Representation.RealReductive.StrictCoinvariantSquareIntegrabilityStatement
import Langlands.Representation.RealReductive.CompactCartanHighestWeightExactness
import Langlands.Representation.RealReductive.FinitelyGeneratedAdmissibleGKFiniteLengthReductionProof
import Langlands.Representation.RealReductive.UnitaryTensoringImage
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.ConnectedCompactCartan

/-! # Constructing discrete series from Blattner models -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Langlands.Archimedean
open scoped TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing
universe u v w w'
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {lam : 𝔱 →ₗ[ℝ] ℂ}

namespace GKModule
variable {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}

/-- The strict inequalities for the coinvariant weights pass through a module equivalence. -/
theorem IsEquivalent.hasStrictCoinvariants (h : X.IsEquivalent Y) (hx : X.HasStrictCoinvariants) :
    Y.HasStrictCoinvariants := by
  obtain ⟨e, he⟩ := h
  intro P hP f hf hk η hη
  have hn : f.comp e.toLinearMap ≠ 0 := by
    intro hz
    apply hf
    ext y
    obtain ⟨x, rfl⟩ := e.surjective y
    exact LinearMap.congr_fun hz x
  apply hx P hP (f.comp e.toLinearMap) hn _ η
  · intro H x
    rw [LinearMap.comp_apply, LinearMap.comp_apply, he.2, hη]
  · intro x h
    exact hk (map_nilradicalPower_le P (X := X) (Y := Y) e.toLinearMap he.2 1
      (Submodule.mem_map_of_mem h))

/-- A module equivalence identifies every compact highest space with the same weight. -/
theorem IsEquivalent.hasBlattnerSpectrum (h : X.IsEquivalent Y) (ht : R.IsCompactCartan 𝔱)
    (hx : R.HasBlattnerSpectrum 𝔱 lam X.lieAction) : R.HasBlattnerSpectrum 𝔱 lam Y.lieAction := by
  obtain ⟨e, he⟩ := h
  obtain ⟨act, sgn, ha, hs⟩ := hx
  refine ⟨act, sgn, ha, fun ν => ?_⟩
  let P := R.positiveRootsOfForm 𝔱 lam
  let E := LinearEquiv.ofBijective (compactHighestWeightMap P ν he)
    ⟨compactHighestWeightMap_injective P ν he e.injective,
      compactHighestWeightMap_surjective P ν ht he e.surjective⟩
  obtain ⟨hfin, hzero, hdim⟩ := hs ν
  refine ⟨FiniteDimensional.of_injective E.symm.toLinearMap E.symm.injective, ?_, ?_⟩
  · intro hn
    apply eq_bot_iff.mpr
    intro y hy
    obtain ⟨x, hx⟩ := E.surjective ⟨y, hy⟩
    have hx0 : x = 0 := Subtype.ext ((Submodule.mem_bot ℂ).mp (hzero hn ▸ x.property))
    rw [hx0, map_zero] at hx
    exact (Submodule.mem_bot ℂ).mpr (congrArg Subtype.val hx.symm)
  · exact fun hn => (congrArg Nat.cast E.finrank_eq.symm).trans (hdim hn)

end GKModule

/-- Construct the algebraic model by pulling the parameter up to the integral cover and
then descending the model. -/
theorem exists_blattnerModel_of_cover (hbuild : IntegralBlattnerConstructionStatement.{u,v,w})
    (hc : CompactCartanIntegralCoverStatement R) (hd : BlattnerModelDescentStatement.{u,v,w} R)
    (hG : ConnectedSpace G) (ht : R.IsCompactCartan 𝔱) (hl : R.IsHarishChandraParameter 𝔱 lam)
    (hr : R.IsRegularParameter 𝔱 lam) :
    ∃ X : GKModule.{u,v,w} R, R.IsBlattnerModel 𝔱 lam X := by
  obtain ⟨B, _, _, _, _, _, H, _, _, _, S, 𝔰, p, e, hH, hs, hp, hparam⟩ := hc hG 𝔱 ht
  obtain ⟨hl', hr', hi⟩ := hparam lam hl hr
  obtain ⟨X, hx⟩ := hbuild B H S hH 𝔰 hs _ hl' hr' hi
  obtain ⟨Y, _, hy, _⟩ := hd hG B H S hH 𝔱 𝔰 ht hs p e hp lam hl hr hl' hr' X hx
  exact ⟨Y, hy⟩

/-- A Blattner model globalizes to an irreducible unitary representation. Under the
strict coinvariant criterion this representation belongs to the discrete series. -/
theorem RealReductiveGroup.IsBlattnerModel.exists_discreteSeries
    {X : GKModule.{u,v,w} R} (hx : R.IsBlattnerModel 𝔱 lam X)
    (hcrit : StrictCoinvariantSquareIntegrabilityStatement.{u,v,w} R)
    (hR : R.IsInnerType) (hz : R.zeroGroup = ⊤)
    [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    (μ : Measure R.zeroGroup) (hμ : μ.IsHaarMeasure) :
    ∃ π : HilbertRepresentation.{v,w} G, π.IsIrreducible ∧ π.IsUnitary ∧ IsDiscreteSeries R π μ ∧
      X.IsEquivalent (GKModule.ofRepresentation π.toFrechet _ _
        (isHarishChandraModuleOf_harishChandra R π.toFrechet)) := by
  obtain ⟨hi, ha, ⟨b, hb⟩, hs, _⟩ := hx
  obtain ⟨π, e, he⟩ := UnitaryCompletion.exists_isUnitaryGlobalization b X.compatible ha
    (fun Y => hb ((1 : ℂ) ⊗ₜ[ℝ] Y) ⟨Y, rfl⟩)
  have heq : X.IsEquivalent (GKModule.ofRepresentation π.toFrechet _ _
      (isHarishChandraModuleOf_harishChandra R π.toFrechet)) := ⟨e, he.map_k, he.map_lie⟩
  have hirr := he.isIrreducible hi
  exact ⟨π, hirr, he.1, hcrit hR hz π hirr he.1 _ _
    (isHarishChandraModuleOf_harishChandra R π.toFrechet) (heq.hasStrictCoinvariants hs) μ hμ, heq⟩

end Langlands.RealReductive

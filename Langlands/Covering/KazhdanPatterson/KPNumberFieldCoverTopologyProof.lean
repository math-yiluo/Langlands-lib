import Langlands.Covering.KazhdanPatterson.KPNumberFieldInfiniteTopologies
import Langlands.Covering.KazhdanPatterson.KPNumberFieldTameSplittings

/-! # Levels, splittings and topologies for the number field covers of Kazhdan–Patterson

Proof of `KPNumberFieldCoverTopologyStatement`. At a tame place the level is the group of integral
points, split by `WeilHilbertSymbol.exists_kpFinitePlaceTameSplitting`; at the other places it is
the trivial subgroup with the trivial splitting. The topology at a finite place is
`WeilHilbertSymbol.kpFiniteTopology`, and at an infinite place it is given by
`WeilHilbertSymbol.exists_kpInfinitePlaceTopology`.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

namespace WeilHilbertSymbol

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty)

/-- **Levels and splittings at one place.** At every place `w` there are a subgroup of the special
linear group, equal to the integral points when `w` is tame, and a splitting of the pushout
extension over it: at a tame place the splitting of `exists_kpFinitePlaceTameSplitting`, and
otherwise the trivial subgroup with the trivial splitting. -/
theorem exists_kpNumberFieldLevelSplitting {r : ℕ}
    (hc : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
    (ρ : ∀ w : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)
    (hcoeff : ∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1))
      (a b : (placeCompletion K w)ˣ),
      ρ w (typeASteinbergDefect α a b) = (kpNumberFieldPlacePairing hζ w a b)⁻¹)
    (w : KTheory.NumberFieldPlace K) :
    ∃ (Jw : Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K w)))
      (sw : Jw →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension),
      (w ∈ kpNumberFieldTamePlaces (K := K) n →
        Jw = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w)) ∧
      ∀ x, (sw x).right = x.val := by
  by_cases hw : w ∈ kpNumberFieldTamePlaces (K := K) n
  · rcases w with w | w
    · obtain ⟨s, hs⟩ :=
        exists_kpFinitePlaceTameSplitting hζ w hw (hc (.inl w)) (ρ (.inl w)) (hcoeff (.inl w))
      exact ⟨_, s, fun _ => rfl, hs⟩
    · exact (show False from hw).elim
  · refine ⟨⊥, 1, fun h => (hw h).elim, fun x => ?_⟩
    rw [Subgroup.mem_bot.mp x.property]
    rfl

end WeilHilbertSymbol

open WeilHilbertSymbol in
/-- **Levels, splittings and topologies for the number field covers.** The levels and splittings
come from `exists_kpNumberFieldLevelSplitting`. At a finite place the topology is
`kpFiniteTopology`, induced from the prescribed local splitting data at `v` and from the tame
splitting data at the other tame places; at an infinite place it is the topology of
`exists_kpInfinitePlaceTopology`. The lifted level is open at every tame place other than `v`
(`kpFiniteTopology_isOpen_liftedLevel`), hence at almost all places. -/
theorem kpNumberFieldCoverTopology : KPNumberFieldCoverTopologyStatement.{u} := by
  intro K _ _ n _ hζ r c hc ρ hcoeff v Dv
  choose J s hJ hs using exists_kpNumberFieldLevelSplitting hζ hc ρ hcoeff
  refine ⟨J, hJ, s, hs, fun w => match w with
    | .inl w => kpFiniteTopology hζ c hc ρ hJ s hs hcoeff v Dv w
    | .inr w => Classical.choose (exists_kpInfinitePlaceTopology hζ c hc ρ hJ s hs hcoeff w),
    ?_, ?_, ?_, ?_⟩
  · rintro (w | w)
    · exact (kpFiniteTopology_properties hζ c hc ρ hJ s hs hcoeff v Dv w).1
    · exact (Classical.choose_spec (exists_kpInfinitePlaceTopology hζ c hc ρ hJ s hs hcoeff w)).1
  · filter_upwards [eventually_kpNumberFieldTamePlaces (K := K) n,
      Filter.eventually_cofinite_ne (Sum.inl v : KTheory.NumberFieldPlace K)] with w hwT hwv
    rcases w with w | w
    · exact kpFiniteTopology_isOpen_liftedLevel hζ c hc ρ hJ s hs hcoeff v Dv w
        (fun h => hwv (congrArg Sum.inl h)) hwT
    · exact (show False from hwT).elim
  · rintro (w | w)
    · exact (kpFiniteTopology_properties hζ c hc ρ hJ s hs hcoeff v Dv w).2.1
    · exact (Classical.choose_spec (exists_kpInfinitePlaceTopology hζ c hc ρ hJ s hs hcoeff w)).2
  · exact kpFiniteTopology_isHomeomorph hζ c hc ρ hJ s hs hcoeff v Dv

end Langlands.KazhdanPatterson

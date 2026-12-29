import Langlands.Endoscopy.Tempered.CosetRestrictionStatement
import Langlands.Endoscopy.Tempered.PinnedTraceStatement

/-! # The generic coefficient on an open subgroup with repetitions -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open MeasureTheory HarmonicAnalysis Whittaker
open scoped Classical
universe g x v j i

namespace WhittakerRestriction

/-- Restrict a self-intertwiner without changing its underlying linear operator. -/
def onSubgroup {G : Type g} [Group G] (H : Subgroup G)
    {V : Type x} [AddCommGroup V] [Module ℂ V] {π : Representation ℂ G V}
    (T : π.IntertwiningMap π) :
    Representation.IntertwiningMap (π.comp H.subtype) (π.comp H.subtype) where
  toLinearMap := T.toLinearMap
  isIntertwining' h := T.isIntertwining' h.val

/-- The paired trace on tests extended by zero, its expansion on the subgroup,
and its value on a test isolating generic classes in the given finite family. -/
def ConnectedTrace {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G))
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
    {J : Type j} [Fintype J] {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
    (R : ∀ b, Representation ℂ G (X b)) (hR : ∀ b, IsAdmissible (R b))
    (hS : ∀ b, IsAdmissible ((R b).comp H.subtype)) (T : ∀ b, (R b).IntertwiningMap (R b))
    (D : ∀ b, Splitting.{g,x,v,i} ((R b).comp H.subtype)) (U : Subgroup H) (χ : U →* ℂˣ) : Prop :=
  let Z := fun b => onSubgroup H (T b)
  let m : ℂ := H.index
  FixesGeneric Z D U χ ∧
  (∑ a : Occ D, if Generic D U χ a then 1 else 0) = H.index ∧
  ∃ c : Occ D → ℂ, Diagonal Z D c ∧
    (∀ a, Generic D U χ a → c a = 1) ∧
    (∑ a, if Generic D U χ a then c a / m else 0) = 1 ∧
    (∀ f, operatorSum μ R hR T (cosetTest H hH 1 f) =
        operatorSum ν (fun b => (R b).comp H.subtype) hS Z f ∧
      operatorSum μ R hR T (cosetTest H hH 1 f) / m =
        ∑ a, c a / m * theta ν D a f) ∧
    ∃ f, (∀ a, theta ν D a f = if Generic D U χ a then 1 else 0) ∧
      operatorSum μ R hR T (cosetTest H hH 1 f) / m = 1

end WhittakerRestriction
open WhittakerRestriction

/-- Transfer simultaneous Whittaker invariance to every generic summand and
compute the normalized trace, assuming the total rank equals the index. -/
def WhittakerRestrictionTraceStatement : Prop :=
  ∀ {G : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (H : Subgroup G) (hH : IsOpen (H : Set G))
    [LocallyCompactSpace H] [MeasurableSpace H] [BorelSpace H]
    (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure],
    ν = μ.comap ((↑) : H → G) → H.index ≠ 0 →
    ∀ {J : Type j} [Fintype J] {X : J → Type x} [∀ b, AddCommGroup (X b)] [∀ b, Module ℂ (X b)]
      (R : ∀ b, Representation ℂ G (X b)) (hR : ∀ b, IsAdmissible (R b))
      (hS : ∀ b, IsAdmissible ((R b).comp H.subtype)) (T : ∀ b, (R b).IntertwiningMap (R b))
      (D : ∀ b, Splitting.{g,x,v,i} ((R b).comp H.subtype))
      (N : Subgroup G) (ξ : N →* ℂˣ) (hN : N ≤ H),
    let U := N.subgroupOf H
    let χ := ξ.comp (Subgroup.subgroupOfEquivOfLe hN).toMonoidHom
    (∀ b (ℓ : functionals N ξ (R b)) y, ℓ.val (T b y) = ℓ.val y) →
    (∑ b, Module.finrank ℂ (functionals N ξ (R b))) = H.index →
    (∀ b a, Outer.AtMostOne U χ ((D b).rep a)) →
    ConnectedTrace H hH μ ν R hR hS T D U χ

end Langlands.Endoscopy.Tempered

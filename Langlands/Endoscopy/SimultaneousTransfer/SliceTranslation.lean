import Langlands.Endoscopy.SimultaneousTransfer.FactorTranslation
import Langlands.Endoscopy.SimultaneousTransfer.MatchedSlice
import Langlands.Endoscopy.SimultaneousTransfer.TransitionCharacter

/-! # Local translation formulas on the centralizer slices of a matching pair -/
noncomputable section
universe u v
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000
set_option synthInstance.maxHeartbeats 100000

namespace LocalMatching
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X : SourceSpace F} {Y : StableSpace F}
  (A : LocalMatching X Y)

/-- Left translations of the two entries, with the auxiliary point upstairs. -/
def displacement (x y : A.N.Pairs Y.E) : rationalPoints Y.J × rationalPoints X.G :=
  (y.val.1.val * x.val.1.val⁻¹, y.val.2 * x.val.2⁻¹)

@[simp] theorem displacement_self (x : A.N.Pairs Y.E) : A.displacement x x = 1 := by
  simp [displacement]

/-- Pairs lying on the two centralizer slices with common norm conjugators. -/
def sameSlices (x y : A.N.Pairs Y.E) : Prop :=
  (A.displacement x y).1 ∈ (rationalTwist Y.φ).centralizer x.val.1.val ∧
  (A.displacement x y).2 ∈ (rationalTwist X.α).centralizer x.val.2 ∧
  A.N.SameConjugators (Y.E.project y.val.1.val) (Y.E.project x.val.1.val) y.val.2 x.val.2

/-- Near a fixed matching pair the displacements lie in a subgroup carrying
one formula for the root norms and the degree-one geometric translation. -/
structure SliceTranslation (x : A.N.Pairs Y.E) where
  S : Subgroup (rationalPoints Y.J × rationalPoints X.G)
  formula : A.A.relative.Translation x S
  nearby : ∀ᶠ b in 𝓝 (1 : rationalPoints Y.J × rationalPoints X.G),
    ∀ y, A.sameSlices x y → A.displacement x y = b → ∃ hb : b ∈ S, formula.Describes y ⟨b, hb⟩

open private TransitionCharacter.subgroup_nonarch from
  Langlands.Endoscopy.SimultaneousTransfer.TransitionCharacter

namespace SliceTranslation
variable {A} {T : Type v} [TopologicalSpace T] {a : T} {y : T → A.N.Pairs Y.E}

/-- Restrict to the subgroup near the identity, extending by one elsewhere. -/
theorem variation (C : A.SliceTranslation (y a))
    (hs : ∀ᶠ t in 𝓝 a, A.sameSlices (y a) (y t))
    (ht : Tendsto (fun t => A.displacement (y a) (y t)) (𝓝 a) (𝓝 1)) :
    Nonempty (A.A.relative.Variation y a) := by
  classical
  let := Plancherel.rationalPoints_nonarchimedeanGroup Y.J
  let := Plancherel.rationalPoints_nonarchimedeanGroup X.G
  let := TransitionCharacter.subgroup_nonarch C.S
  let b := fun t => A.displacement (y a) (y t)
  let h : T → C.S := fun t => if hb : b t ∈ C.S then ⟨b t, hb⟩ else 1
  have near : ∀ᶠ t in 𝓝 a, (h t).val = b t ∧ C.formula.Describes (y t) (h t) := by
    filter_upwards [hs, ht.eventually C.nearby] with t hst hn
    obtain ⟨hb, hd⟩ := hn _ hst rfl
    dsimp only [h, b]
    rw [dite_eq_left hb]
    exact ⟨rfl, hd⟩
  have ha : h a = 1 := Subtype.ext (near.self_of_nhds.1.trans (A.displacement_self _))
  have hh : Tendsto h (𝓝 a) (𝓝 1) := by
    apply tendsto_subtype_rng.mpr
    exact ht.congr' (near.mono fun t h => h.1.symm)
  exact ⟨C.formula.variation ha hh (near.mono fun t h => h.2)⟩

end SliceTranslation

/-- Pointwise formulas on pairs suffice for variation on every compact norm track. -/
theorem sliceVariation_of_translation (C : ∀ x, Nonempty (A.SliceTranslation x)) :
    A.SliceVariation := by
  intro T _ _ _ δ p a B hd hδ hp
  refine (C (B.pair a)).some.variation (Eventually.of_forall fun t =>
    ⟨hδ t, hp t, B.common t⟩) ?_
  have hc : Continuous (fun t => A.displacement (B.pair a) (B.pair t)) :=
    ((hd.subtype_val).mul continuous_const).prodMk (B.continuous.mul continuous_const)
  exact (A.displacement_self (B.pair a)) ▸ hc.tendsto a

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

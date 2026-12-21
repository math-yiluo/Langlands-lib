import Langlands.Endoscopy.SimultaneousTransfer.NestedLevi
import Langlands.Endoscopy.SimultaneousTransfer.LocalGrading
import Langlands.Endoscopy.SimultaneousTransfer.TargetGrading

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u w
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (Z : LocalFamily.{u,w} F)

/-- Further proper Levis and Weyl groups used for the cuspidal subspaces
in each degree. The labels refer to the original local family. -/
structure LeviTowers where
  degree : Z.Proper → ℕ
  bounded : ∃ N, ∀ p, degree p < N
  reps : Set Z.Proper
  representative : ∀ p i, Z.label i = some p → p ∈ reps
  weyl : ∀ p, Subgroup ((Z.M p).tests.Q ≃ₗ[ℂ] (Z.M p).tests.Q)
  lower : Z.Proper → Type w
  source : ∀ p, lower p → SourceSpace F
  embedding : ∀ p k, SourceLevi (Z.M p) (source p k)
  further : Z.Plus → Type w
  target : ∀ i, further i → StableSpace F
  stable : ∀ i k, TargetLevi (Z.Y i) (target i k)

namespace LeviTowers
variable {Z} (A : Z.LeviTowers) (d : DescentLaws.{u})

def fixed (p : Z.Proper) : Submodule ℂ (Z.M p).tests.Q where
  carrier := {x | ∀ a ∈ A.weyl p, a x = x}
  zero_mem' := fun a _ => map_zero a
  add_mem' := fun hx hy a ha => by rw [map_add, hx a ha, hy a ha]
  smul_mem' := fun c _ hx a ha => by rw [map_smul, hx a ha]

/-- Use joint kernels of the proper restrictions and take Weyl invariants
on the source. -/
def grading : Z.Grading where
  degree := A.degree
  bounded := A.bounded
  reps := A.reps
  representative := A.representative
  cusp p := (⨅ k, LinearMap.ker ((A.embedding p k).constant d)) ⊓ A.fixed p
  stableCusp i := ⨅ k, LinearMap.ker ((A.stable i k).restrict d)

/-- A deeper source embedding occurs at higher degree up to rational conjugacy.
The chosen direct embedding need only be supplied in Levi coordinates. -/
def higher (p : Z.Proper) (k : A.lower p) : Prop :=
  ∃ D : LeviCoordinates Z.X.α (A.source p k).α,
    (Z.sourceLevi p).L.Nested (A.embedding p k).L D ∧
    ∀ q : D.regular, ∃ r, A.degree p < A.degree r ∧
      ∃ (s : (Z.sourceLevi r).L.regular) (g : rationalPoints Z.X.G),
        (rationalTwist Z.X.α).conj g ((Z.sourceLevi r).L.ambient s).val = (D.ambient q).val

/-- The action on a common regular row is induced by ambient conjugation
with the orbital character weight. -/
def normalizes (p : Z.Proper) : Prop :=
  ∀ a ∈ A.weyl p, ∀ q : (Z.sourceLevi p).L.regular,
    ∃ (s : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient s).val =
        ((Z.sourceLevi p).L.ambient q).val ∧
      ∀ x, (Z.M p).tests.eval q.val (a x) =
        ((Z.X.D.ω g)⁻¹ : ℂˣ).val * (Z.M p).tests.eval s.val x

structure SourceIncidence : Prop where
  finite : A.reps.Finite
  coherent : Z.X.D.Coherent
  cover : ∀ r, ∀ q : (Z.sourceLevi r).L.regular, ∃ p ∈ A.reps, A.degree p = A.degree r ∧
    ∃ (s : (Z.sourceLevi p).L.regular) (g : rationalPoints Z.X.G),
      (rationalTwist Z.X.α).conj g ((Z.sourceLevi p).L.ambient s).val =
        ((Z.sourceLevi r).L.ambient q).val
  successive : ∀ p ∈ A.reps, ∀ k, A.higher p k
  action : ∀ p ∈ A.reps, A.normalizes p

theorem sourceGeometry (h : A.SourceIncidence) : (A.grading d).SourceGeometry := by
  refine ⟨h.finite, h.coherent, h.cover, ?_⟩
  intro p hp x vanish equiv
  constructor
  · refine (Submodule.mem_iInf _).mpr ?_
    intro k
    obtain ⟨D, tower, inc⟩ := h.successive p hp k
    change (A.embedding p k).constant d x = 0
    apply SourceRestriction.eq_of_eval (L := D) (A.source p k).d d.separation
    intro q
    obtain ⟨r, hr, s, g, hg⟩ := inc q
    rw [map_zero]
    apply ((A.embedding p k).eval d ⟨_, tower.regular q⟩ x).trans
    apply vanish ⟨_, tower.upper q⟩ r hr s g
    rw [tower.ambient]
    exact hg
  · intro a ha
    apply SourceRestriction.eq_of_eval (L := (Z.sourceLevi p).L) (Z.M p).d d.separation
    intro q
    obtain ⟨s, g, hg, weight⟩ := h.action p hp a ha q
    exact (weight x).trans (equiv q s g hg).symm

/-- Every direct regular point for the deeper stable Levi lies over an
irrelevant or higher-degree occurrence, allowing stable and central motion. -/
def TargetIncidence : Prop :=
  ∀ e r p, Z.label (Z.pair e r) = some p → ∀ k,
    ∃ D : AuxiliaryLevi (Z.upper e).E (A.target (Z.pair e r) k).E,
      (Z.targetLevi e r).W.up.Nested (A.stable (Z.pair e r) k).W.up D.up ∧
      ∀ q : D.up.regular, ¬ (A.grading d).survives (A.degree p) e (D.up.ambient q)

theorem targetGeometry (h : A.TargetIncidence d) : (A.grading d).TargetGeometry d := by
  intro e r p hp x vanish
  refine (Submodule.mem_iInf _).mpr ?_
  intro k
  obtain ⟨D, tower, inc⟩ := h e r p hp k
  apply vanish _ (A.stable (Z.pair e r) k)
  intro b zero
  let V := A.target (Z.pair e r) k
  apply StableRestriction.eq_of_eval D V.s V.coherent V.central d.stableSeparation
  intro q
  rw [map_zero]
  apply zero
  refine ⟨tower.regular q, tower.upper q, ?_⟩
  change ¬ (A.grading d).survives (A.degree p) e
    ((Z.targetLevi e r).W.up.ambient ⟨_, tower.upper q⟩)
  rw [tower.ambient]
  exact inc q

end LeviTowers
end Langlands.Endoscopy.SimultaneousTransfer.LocalFamily

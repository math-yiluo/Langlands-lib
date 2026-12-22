import Langlands.Stabilization.Local.Weighted.Expansions.Rho
import Langlands.Endoscopy.SimultaneousTransfer.LeviTowers
import Langlands.Endoscopy.SimultaneousTransfer.WeylAction

/-! # The image comparison for normalized parabolic restriction -/

open CategoryTheory AlgebraicGeometry Filter Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open scoped CategoryTheory.MonObj PointInstances

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u w z

/-- The lifting argument for MW II.3.1 with a common collection of Levi
spaces. `X` plays the role of the ambient group, `Z.X` that of a subsystem.
Use matched rational conjugations for the deeper Levi spaces and the
weighted normalizer actions for the degree under consideration. -/
def RestrictionImageStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (d : DescentLaws.{u})
    (X : SourceSpace F) (Z : LocalFamily.{u,w} F) (A : Z.LeviTowers)
    (T : Type z) [TopologicalSpace T] [ZeroDimensionalSpace T] (C : OrbitParameter Z.X.α T),
    (A.grading d).SourceGerms C → A.reps.Finite →
    X.D.Coherent → ∀ c : Z.X.D.Coherent,
    ∀ P : Set Z.Proper, P ⊆ A.reps →
    ∀ B : ∀ p : P, SourceLevi X (Z.M p),
    (∀ p : P, A.weyl p ≤ ((Z.sourceLevi p).weylAction c).range) →
    (∀ (p : P) (n : (Z.sourceLevi p).rationalNormalizer),
      ∃ m : (B p).rationalNormalizer, X.D.ω m.val = Z.X.D.ω n.val ∧
        (B p).twistedMap m = (Z.sourceLevi p).twistedMap n) →
    (∀ (p : P) (k : A.lower p),
      ∃ D : LeviCoordinates X.α (A.source p k).α,
      ∃ h : (B p).L.Nested (A.embedding p k).L D,
      ∀ q : D.regular, ∃ r : P, A.degree p < A.degree r ∧
        ∃ (s : (B r).L.regular) (hs : s.val ∈ (Z.sourceLevi r).L.regular)
          (hq : h.intermediate q ∈ (Z.sourceLevi p).L.regular)
          (g : rationalPoints X.G) (g' : rationalPoints Z.X.G),
          X.D.ω g = Z.X.D.ω g' ∧
          (rationalTwist X.α).conj g ((B r).L.ambient s).val = (D.ambient q).val ∧
          (rationalTwist Z.X.α).conj g' ((Z.sourceLevi r).L.ambient ⟨_,hs⟩).val =
            ((Z.sourceLevi p).L.ambient ⟨_,hq⟩).val) →
    (∀ x, ∃ y, ∀ p : P, (Z.sourceLevi p).constant d y = (B p).constant d x) ∧
    ∀ p : P, LinearMap.range ((B p).constant d) ≤ LinearMap.range ((Z.sourceLevi p).constant d) ∧
      ∀ L, orbitalAnn (A := (Z.M p).tests) L ((Z.sourceLevi p).constant d) ≤
        orbitalAnn (A := (Z.M p).tests) L ((B p).constant d)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.RestrictionImageStatement

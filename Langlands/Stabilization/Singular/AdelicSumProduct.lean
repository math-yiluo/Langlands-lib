import Langlands.Stabilization.Singular.AdelicClassProduct
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Topology.Algebra.InfiniteSum.Basic

/-! # Expansion of products of local class sums -/

noncomputable section
namespace Langlands.Stabilization.Singular

open _root_.CategoryTheory _root_.AlgebraicGeometry Global Elliptic Function
open scoped _root_.CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1200000

/-- Finite support and convergence of the expansion indexed by actual adelic
classes, when the good-place factors are the unit mass at the reference class. -/
def AdelicSumProductStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom] (r : SemisimpleDatum F G)
    (a : AdelicClasses F G r.geometricClass) (S : Finset (Place F))
    (w : ∀ v : Place F, ConjClasses (PlaceGroupPoints F G v) → ℂ),
    (∀ v, (support (w v)).Finite) → (∀ v c, w v c ≠ 0 → MatchesAt r v c) →
    (∀ v ∉ S, w v (classAt a v) = 1 ∧ ∀ c, c ≠ classAt a v → w v c = 0) →
    let term := fun b : AdelicClasses F G r.geometricClass => ∏ᶠ v, w v (classAt b v)
    let total := fun v => ∑ᶠ c, w v c
    (∀ b : AdelicClasses F G r.geometricClass,
      (mulSupport fun v => w v (classAt b v)).Finite ∧
      HasProd (fun v => w v (classAt b v)) (term b) ∧
      (term b ≠ 0 ↔ ∀ v, w v (classAt b v) ≠ 0)) ∧
    (support term).Finite ∧ mulSupport total ⊆ S ∧
    (∑ᶠ b, term b) = ∏ᶠ v, total v ∧
    HasSum term (∏ᶠ v, total v) ∧ HasProd total (∑ᶠ b, term b)

end Langlands.Stabilization.Singular

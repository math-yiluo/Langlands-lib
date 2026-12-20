import Langlands.Stabilization.Elliptic.AdelicFibre
import Langlands.Galois.RestrictedRamification.PlaceEmbeddings
import Langlands.Global.AdelicGroupLocalPoints

/-! # Geometric lifts of a tuple of conjugacy classes -/

noncomputable section

open _root_.AlgebraicGeometry CategoryTheory Langlands.Global Langlands.Galois
open scoped CategoryTheory.MonObj

set_option autoImplicit false

universe u

namespace Langlands.Stabilization.Geometric.Descent

variable (F : Type u) [Field F] [NumberField F]
  (G : GroupScheme (Spec (CommRingCat.of F)))

/-- Algebraic closure of the completion, viewed as an algebra over the number field. -/
def localClosure : Place F → CommAlgCat.{u} (CommRingCat.of F)
  | .inl w => CommAlgCat.of F (AlgebraicClosure w.Completion)
  | .inr v => CommAlgCat.of F (AlgebraicClosure (v.adicCompletion F))

/-- Extension of geometric coefficients using the chosen embeddings at all places. -/
def closureMap (e : PlaceEmbeddings F (AlgebraicClosure F)) :
    (v : Place F) → CommAlgCat.of F (AlgebraicClosure F) ⟶ localClosure F v
  | .inl w => CommAlgCat.ofHom (e.infinite w)
  | .inr v => CommAlgCat.ofHom (e.finite v)

/-- A family of geometric classes over the completions indexed by `S`. -/
abbrev LocalClasses (S : Finset (Place F)) :=
  (v : S) → ConjClasses (G.affinePoints (localClosure F v.val))

/-- Localization on geometric classes. -/
def localizeGeometric (e : PlaceEmbeddings F (AlgebraicClosure F))
    (S : Finset (Place F)) (z : Elliptic.GeometricClass F G) : LocalClasses F G S :=
  fun v => ConjClasses.map (G.affinePointMap (closureMap F e v.val)) z

/-- Scalar extension from an algebraically closed field detects conjugacy, even
into a nonzero test ring. In particular, the geometric lifts of a local tuple
at a nonempty set of places form an empty set or a singleton. -/
def GeometricLiftStatement : Prop :=
  (∀ (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
     [LocallyOfFiniteType H.X.hom] (K : Type u) [Field K] [Algebra k K] [IsAlgClosed K]
     (B : CommAlgCat.{u} (CommRingCat.of k)) [Nontrivial B]
     (f : CommAlgCat.of k K ⟶ B), Function.Injective (ConjClasses.map (H.affinePointMap f))) ∧
  (∀ (L : Type u) [Field L] [NumberField L] (H : GroupScheme (Spec (CommRingCat.of L)))
     [LocallyOfFiniteType H.X.hom] (e : PlaceEmbeddings L (AlgebraicClosure L))
     (S : Finset (Place L)), S.Nonempty → ∀ d : LocalClasses L H S,
     Subsingleton {z : Elliptic.GeometricClass L H // localizeGeometric L H e S z = d})

end Langlands.Stabilization.Geometric.Descent

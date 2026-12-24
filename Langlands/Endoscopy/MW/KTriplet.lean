import Langlands.Endoscopy.MW.KPinned
import Langlands.Endoscopy.MW.Triplet
import Langlands.Endoscopy.MW.RealKExistence

/-! # Real twisted K-triplets and the common Weil class -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Multiplicative
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open LocalDuality

attribute [local instance] componentAffine componentFiniteType geometricAffine

/-- A real K-space with the finite pinned twist and the central Weil class
specified at one pinned component. -/
structure KTriplet where
  space : KSpace
  i : space.family.Index
  p : ComponentPin (space.family.component i)
  T : RealTriplet p
  twist : T.θ = space.θ i

namespace KSpace
variable (K : KSpace)

/-- Comparisons for all pairs of components with arbitrary pinnings. -/
abbrev ClassTransport := ∀ (i j : K.family.Index) (p : ComponentPin (K.family.component i))
    (q : ComponentPin (K.family.component j)),
  WeilClass p realWeilProjection ≃* WeilClass q realWeilProjection

/-- The comparison from `i` to `j` precomposes on the contravariant coweight
lattice. The formula must work on every continuous representative. -/
def TransportsClasses (E : K.ClassTransport) : Prop :=
  ∀ i j p q (a : WeilCocycles p realWeilProjection),
    ∃ b : WeilCocycles q realWeilProjection,
      E i j p q (centralClass _ _ a) = centralClass _ _ b ∧
      ∀ w y, (b.val w).val (ofAdd y) =
        (a.val w).val (ofAdd ((K.pinnedComparison j i q p).coweightMap y))

/-- The comparisons identify the classes independently of the route. -/
def CoherentClasses (E : K.ClassTransport) : Prop :=
  (∀ i p a, E i i p p a = a) ∧
  ∀ i j l p q r a, E i l p r a = E j l q r (E i j p q a)

end KSpace

/-- Realize the specified real triplet, including its pinning and class, and
transport it uniquely to any pinned component of the real K-space. -/
def KTripletStatement : Prop :=
  (∀ {G : GroupScheme (Spec (CommRingCat.of ℝ))} [IsAffineHom G.X.hom]
    [LocallyOfFiniteType G.X.hom] (p : GaloisPinningData ℝ (AlgebraicClosure ℝ) G)
    (T : RealTriplet p), ∃ A : KTriplet,
      (A.space.family.component A.i).G = G ∧ HEq A.p p ∧ HEq A.T T) ∧
  (∀ K : KSpace, ∃! E : K.ClassTransport, K.TransportsClasses E) ∧
  (∀ (K : KSpace) (E : K.ClassTransport), K.TransportsClasses E → K.CoherentClasses E) ∧
  ∀ (A : KTriplet) (E : A.space.ClassTransport), A.space.TransportsClasses E →
    ∀ j (q : ComponentPin (A.space.family.component j)),
      ∃! T : RealTriplet q, T.θ = A.space.θ j ∧ T.a = E A.i j A.p q A.T.a

end Langlands.Endoscopy.MW

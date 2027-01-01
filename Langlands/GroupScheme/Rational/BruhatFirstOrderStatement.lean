import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Rational.Characters
import Langlands.GroupScheme.Rational.StandardParabolic
import Mathlib.Basic.Real.Basic

/-! # The linear term of the normalized finite-field Bruhat sum -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- The number of simple relative roots with one-dimensional weight space. -/
def multiplicityOneSimpleRootCount {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    {S : CommGroupScheme (Spec (CommRingCat.of k))} (i : S.toGrp ⟶ G)
    (ν : cocharacterLattice S) : ℕ :=
  Nat.card {a : simpleRelativeRoots i ν // Module.finrank k (weightSpace i a.val) = 1}

/-- For a maximal split torus with maximal torus centralizer, the normalized
Bruhat sum has linear coefficient the number of simple roots of multiplicity
one. The quadratic remainder has a uniform bound in the group dimension. -/
def BruhatFirstOrderStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom G.X.hom], IsConnectedReductive G →
    ∀ (S T : CommGroupScheme (Spec (CommRingCat.of k))) [IsAffineHom T.toGrp.X.hom]
      (i : S.toGrp ⟶ G), IsMaximalSplitTorus i →
    ∀ (j : T.toGrp ⟶ G), IsMaximalTorus j → (torusCentralizer i).IsRepresentedBy j →
    ∀ (ν : cocharacterLattice S), IsGenericCocharacter i ν →
    let q : ℝ := Nat.card k
    let d := Lie.dimension G
    ∃ E : ℝ, 0 ≤ E ∧ E ≤ (d.factorial : ℝ) / q ^ 2 ∧
      (Nat.card (rationalPoints G) : ℝ) / q ^ d =
        (Nat.card (rationalPoints T.toGrp) : ℝ) / q ^ Lie.dimension T.toGrp *
          (1 + (multiplicityOneSimpleRootCount i ν : ℝ) / q + E)

end Langlands.GroupScheme

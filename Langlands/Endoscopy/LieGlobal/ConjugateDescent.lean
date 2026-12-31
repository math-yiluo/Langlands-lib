import Langlands.Endoscopy.LieGlobal.ToralDescent

/-! # Descent of rational centralizer points along a Lie conjugator -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

/-- An algebra-valued conjugator carries rational points of the full torus
centralizer to rational points, independently of the test algebra. -/
def ConjugateDescentStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    {X Y : Additive (lieKernel G k)}, HasToralCentralizer X →
    ∀ (A : Type u) [CommRing A] [Nontrivial A] [Algebra k A] (g : Lie.AffinePoints G A),
      adjoint G A g (lieKernelMapLinear G (Algebra.ofId k A) X) =
        lieKernelMapLinear G (Algebra.ofId k A) Y →
    ∀ z : Lie.AffinePoints G k, adjoint G k z X = X →
      ∃! w : Lie.AffinePoints G k, adjoint G k w Y = Y ∧
        ∀ (B : Type u) [CommRing B] [Algebra k B] (h : Lie.AffinePoints G B),
          adjoint G B h (lieKernelMapLinear G (Algebra.ofId k B) X) =
            lieKernelMapLinear G (Algebra.ofId k B) Y →
          Lie.affineMap G (Algebra.ofId k B) w =
            h * Lie.affineMap G (Algebra.ofId k B) z * h⁻¹

end Langlands.Endoscopy.LieGlobal

import Langlands.Endoscopy.LieGlobal.LieOrbital
import Langlands.GroupScheme.Lie.BracketBaseChange
import Langlands.GroupScheme.Lie.ElementCentralizer
import Langlands.GroupScheme.Torus.MaximalAmbient

/-! # Descending the torus centralizer of a projected conjugate -/

noncomputable section

open CategoryTheory AlgebraicGeometry NumberField
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open Global Global.AdelicGroupPoints GroupScheme

universe u

/-- The entire scheme-theoretic centralizer of the Lie element is a torus. -/
def HasToralCentralizer {k : Type u} [Field k]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (X : Additive (lieKernel G k)) : Prop :=
  ∃ (C : GroupScheme (Spec (CommRingCat.of k))) (i : C ⟶ G),
    (Lie.elementCentralizer G X.toMul).IsRepresentedBy i ∧ IsTorus C

/-- Map a Lie vector at the adeles to the actual base-changed group. -/
def projectedLie {k K : Type u} [Field k] [NumberField k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom]
    (π : Adeles k →ₐ[k] K) (y : Additive (lieKernel G (Adeles k))) :
    Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K) :=
  (Lie.kernelBaseChangeLinearEquiv k K G K).symm (lieKernelMapLinear G π y)

/-- Project the adelic conjugate of a diagonal rational Lie vector. -/
def projectedConjugate {k K : Type u} [Field k] [NumberField k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [IsAffineHom ((GroupScheme.baseChange (algebraBaseMap k K)).obj G).X.hom]
    (π : Adeles k →ₐ[k] K) (X : Additive (lieKernel G k)) (g : AdelicGroupPoints k G) :
    Additive (lieKernel ((GroupScheme.baseChange (algebraBaseMap k K)).obj G) K) :=
  projectedLie π (adjoint G (Adeles k) g
    (lieKernelMapLinear G (Algebra.ofId k (Adeles k)) X))

/-- If one projected conjugate has torus centralizer, the rational centralizer
is a torus and the norm-one adelic stabilizer is commutative. -/
def ToralDescentStatement : Prop :=
  ∀ {k K : Type u} [Field k] [NumberField k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffine G.X.left]
    [LocallyOfFiniteType G.X.hom],
    let G' := (GroupScheme.baseChange (algebraBaseMap k K)).obj G
    ∀ [IsAffineHom G'.X.hom] (π : Adeles k →ₐ[k] K)
      (X : Additive (lieKernel G k)) (g : AdelicGroupPoints k G),
      HasToralCentralizer (projectedConjugate π X g) →
      HasToralCentralizer X ∧ ∀ a b : adelicLieStabilizer X, a * b = b * a

end Langlands.Endoscopy.LieGlobal

import Langlands.GroupScheme.Rational.StandardParabolic
import Langlands.GroupScheme.Reductive.Basic

/-! # Simple-root coverage in rational Lie coordinates -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.LieGlobal

open GroupScheme

universe u

/-- Sum in the character lattice with the specified simple-root multiplicities. -/
def rootSum {k : Type u} [Field k] {T : CommGroupScheme (Spec (CommRingCat.of k))}
    {Δ : Set (characterLattice T)} [Fintype Δ] (m : Δ → ℕ) : characterLattice T :=
  ∑ α, m α • α.val

/-- In a rational weight basis a Lie vector outside the parabolic omitting `α`
has a nonzero coordinate of negative weight involving `α`. -/
def RootCoordinatesStatement : Prop :=
  ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom], IsConnectedReductive G →
    ∀ {T : CommGroupScheme (Spec (CommRingCat.of k))} (i : T.toGrp ⟶ G),
    IsMaximalSplitTorus i → ∀ ν, IsGenericCocharacter i ν →
    ∀ [Fintype (simpleRelativeRoots i ν)],
    ∃ (n : ℕ) (b : Module.Basis (Fin n) k (Additive (lieKernel G k)))
      (w : Fin n → characterLattice T) (m : Fin n → simpleRelativeRoots i ν → ℕ),
      (∀ l, b l ∈ weightSpace i (w l)) ∧
      (∀ l, -w l = rootSum (m l) ∨ w l = rootSum (m l)) ∧
      ∀ (α : simpleRelativeRoots i ν) (X : Additive (lieKernel G k)),
        X.toMul.val ∉ (standardParabolic i ν (simpleRelativeRoots i ν \ {α.val})).carrier _ →
        ∃ l, b.repr X l ≠ 0 ∧ 0 < m l α ∧ -w l = rootSum (m l)

end Langlands.Endoscopy.LieGlobal

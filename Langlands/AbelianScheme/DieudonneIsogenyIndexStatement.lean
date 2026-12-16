import Langlands.AbelianScheme.PDivisibleGroupFunctor
import Langlands.AbelianScheme.IsogenySpecialization
import Langlands.Geometry.FormalGroup.DieudonneTowerHom
import Mathlib.AlgebraicGeometry.Morphisms.FlatRank
import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! # The index of an isogeny on contravariant integral Dieudonné modules -/

open CategoryTheory AlgebraicGeometry

namespace Langlands.FiniteDieudonneRealization

open AbelianScheme

universe u

/-- The actual integral pullback is injective, and the length of its
cokernel equals the p-adic order of the isogeny degree. -/
def IsogenyIndexStatement : Prop :=
  ∀ {p : ℕ} [Fact p.Prime] {k : Type u} [Field k] [IsAlgClosed k] [CharP k p]
    [PerfectRing k p] (D : FiniteDieudonneRealization p k)
    {A B : AbelianScheme (Spec (CommRingCat.of k))} (f : A ⟶ B), IsIsogeny f →
    ∀ y : B.X.left,
    let t := (pDivisibleGroupFunctor (CommRingCat.of k) p).map f
    let φ := (D.pull t).val
    Function.Injective φ ∧
      (Module.length (WittVector p k)
        ((D.system (A.pDivisibleGroup p)).limit.X ⧸ LinearMap.range φ)).toNat =
        padicValNat p ((hom f).finrank y)

end Langlands.FiniteDieudonneRealization

import Langlands.Ngo.ToralOrbitSum

/-! # Integral directions detecting the roots vanishing on a toral vector -/

namespace Langlands.Endoscopy.Weighted

universe i x y u

/-- The annihilator of a toral vector is a Levi root subsystem. The cutting
cocharacter can be chosen fixed by every Weyl element fixing the vector. -/
def ToralLeviDirectionStatement : Prop :=
  ∀ {ι : Type i} [Finite ι] {X : Type x} {Y : Type y} [AddCommGroup X] [AddCommGroup Y]
    [Module.Free ℤ X] [Module.Finite ℤ X] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    (P : RootDatum ι X Y) [P.IsReduced] {K : Type u} [Field K],
    IsUnit (Nat.card P.weylGroup : K) → ∀ Z : X →ₗ[ℤ] K,
    ∃ ν : Y, (∀ a : ι, P.toLinearMap (P.root a) ν = 0 ↔ Z (P.root a) = 0) ∧
      ∀ w : P.weylGroup, (∀ χ : X, Z (w • χ) = Z χ) →
        ∀ χ : X, P.toLinearMap (w • χ) ν = P.toLinearMap χ ν

end Langlands.Endoscopy.Weighted

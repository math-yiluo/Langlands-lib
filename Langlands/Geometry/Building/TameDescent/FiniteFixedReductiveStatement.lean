import Langlands.Geometry.Building.TameDescent.FiniteFixedSmooth
import Langlands.GroupScheme.Reductive.Basic

/-! # Reductive neutral components of fixed groups of finite actions of invertible order -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.Geometry.Building

open Langlands.GroupScheme

/-- **Fixed points of a finite group of invertible order** (Prasad–Yu 2002, Theorem 2.1;
Richardson 1982, Proposition 10.1.5). Let `H` be a connected reductive group over a field `k`
and `Θ` a finite group, of order invertible in `k`, acting on `H` through `θ`. Every closed
subgroup `c : C ⟶ H` representing the fixed points `H^Θ` is smooth, and its identity component
`(H^Θ)⁰` is connected reductive. -/
def FiniteFixedReductiveStatement : Prop :=
  ∀ (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
    (hH : IsConnectedReductive H) (Θ : Type u) [Group Θ] [Finite Θ],
    (Nat.card Θ : k) ≠ 0 → ∀ (θ : Θ →* Aut H)
    (C : GroupScheme (Spec (CommRingCat.of k))) (c : C ⟶ H),
      IsFixedPointRepresentation θ c → ∀ hcl : IsClosedSubgroup c,
      ∃ hC : Smooth C.X.hom,
        letI : Smooth C.X.hom := hC
        letI : IsAffineHom H.X.hom := hH.isAffineHom
        letI : IsClosedImmersion c.hom.hom.left := hcl
        letI : IsAffineHom C.X.hom := by
          have h : IsAffineHom (c.hom.hom.left ≫ H.X.hom) := inferInstance
          simpa only [Over.w] using h
        IsConnectedReductive (identityComponent C)

end Langlands.Geometry.Building

import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Reductive.IsogenyRootIndex
import Langlands.GroupScheme.Reductive.Pinning
import Langlands.LinearAlgebra.SmallTypeAComponentRootBound

/-! # Lie-dimension bound for split reductive groups with only type A components -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open Langlands.LinearAlgebra.SimplyConnectedCartanComponents

namespace Langlands.GroupScheme

set_option backward.isDefEq.respectTransparency false

/-- A split reductive group whose maximal torus has dimension at most `r ≤ 8`
and whose absolute simple rank is less than `r` has Lie dimension at most `r²`
if all its simple Cartan components have type A. -/
def SplitTypeAComponentDimensionStatement : Prop :=
  ∀ (k : Type u) [Field k] (H : GroupScheme (Spec (CommRingCat.of k)))
    [IsAffineHom H.X.hom] [LocallyOfFiniteType H.X.hom] (p : SplitPinning H) (r : ℕ),
    haveI := p.isSplitTorus.isAffineHom
    r ≤ 8 → Lie.dimension p.torus.toGrp ≤ r → Nat.card p.base.support < r →
      (∀ c : Component p.base, ∃ (n : ℕ)
        (e : {a : p.base.support // component p.base a = c} ≃ Fin n),
          ∀ i j, p.rootDatum.pairing (e.symm i).val.val (e.symm j).val.val =
            CartanMatrix.A n i j) →
      Lie.dimension H ≤ r ^ 2

theorem splitTypeAComponentDimension : SplitTypeAComponentDimensionStatement.{u} := by
  intro k _ H _ _ p r hr htorus hsimple hA
  let : IsAffineHom p.torus.toGrp.X.hom := p.isSplitTorus.isAffineHom
  let : Finite p.rootIndex := p.finiteRootIndex
  let : p.rootDatum.IsReduced := p.isReduced
  let t := Nat.card p.base.support
  have htr : t + 1 ≤ r := hsimple
  have ht7 : t ≤ 7 := by omega
  have hc := Langlands.LinearAlgebra.card_root_le_of_typeA_components _ p.base ht7 hA
  have hdim : Lie.dimension H = Lie.dimension p.torus.toGrp + Nat.card p.rootIndex :=
    p.isRootDatum.finrank_lie_eq_torus_add_card p.isConnectedReductive p.isSplitTorus p.isMaximalTorus
  calc
    Lie.dimension H = Lie.dimension p.torus.toGrp + Nat.card p.rootIndex := hdim
    _ ≤ r + t * (t + 1) := Nat.add_le_add htorus hc
    _ ≤ r + t * r := Nat.add_le_add_left (Nat.mul_le_mul_left t htr) r
    _ = r * (t + 1) := by rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm r t, Nat.add_comm]
    _ ≤ r ^ 2 := by
      rw [pow_two]
      exact Nat.mul_le_mul_left r htr

end Langlands.GroupScheme

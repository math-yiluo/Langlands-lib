import Langlands.GroupScheme.Reductive.RootDatum
import Langlands.GroupScheme.Lie.DimensionInduction
import Langlands.GroupScheme.Derived.Basic
import Langlands.GroupScheme.Torus.LatticeGalois
import Langlands.GroupScheme.Dynamic.CentralizerReductiveTransport
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import Mathlib.LinearAlgebra.RootSystem.Reduced

/-! # Statement: the dimension of the derived group in terms of the coroots -/

set_option backward.isDefEq.respectTransparency false

noncomputable section

universe u v

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- **Dimension of the derived group.** Let `G` be a connected reductive group over a field `k`,
let `d : D ⟶ G` be its derived subgroup and let `i : T ⟶ G` be a maximal torus of `G` over `k`.
Let `P` be a reduced root datum, indexed by a finite type `J`, of the base change of `i` to an
algebraic closure `K` of `k`, on the character and cocharacter lattices of `T_K`. Then the Lie
algebra of `D` has dimension the number `Nat.card J` of roots plus the rank of the lattice
spanned by the coroots.

This is a statement only; nothing is proved here. -/
def DerivedLieDimensionCorootStatement : Prop :=
  ∀ (k : Type u) [Field k] (G : GroupScheme (Spec (CommRingCat.of k)))
    (hG : IsConnectedReductive G) (D : GroupScheme (Spec (CommRingCat.of k))) (d : D ⟶ G)
    (hd : IsDerivedSubgroup d) (T : CommGroupScheme (Spec (CommRingCat.of k)))
    (i : T.toGrp ⟶ G), IsMaximalTorus i →
    ∀ hK : IsConnectedReductive
        ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).obj G),
      haveI := hK.isAffineHom
      ∀ (J : Type v) [Finite J]
        (P : RootDatum J
          (characterLattice ((CommGroupScheme.baseChange
            (algebraBaseMap k (AlgebraicClosure k))).obj T))
          (cocharacterLattice ((CommGroupScheme.baseChange
            (algebraBaseMap k (AlgebraicClosure k))).obj T))),
        IsRootDatumOf ((GroupScheme.baseChange (algebraBaseMap k (AlgebraicClosure k))).map i) P →
        P.IsReduced →
          (haveI := hG.isAffineHom
           haveI := hd.1.isAffineHom
           Lie.dimension D) =
            Nat.card J + Module.finrank ℤ (Submodule.span ℤ (Set.range P.coroot))

end Langlands.GroupScheme

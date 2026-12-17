import Langlands.Ngo.Counting.SchemeCocycle
import Langlands.Cohomology.Profinite.Functoriality

/-! # First cohomology of the geometric component group -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.ProfiniteCohomology Langlands.GroupTheory

universe u

/-- The geometric component projection induces an isomorphism on continuous
first cohomology. Evaluation at geometric Frobenius identifies the latter
with torsion in the component coinvariants. -/
def ComponentH1Statement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom],
    let c := componentProjection k G
    let frob := FiniteField.geometricFrobenius k (AlgebraicClosure k)
    ∃ act : MulDistribMulAction (Gal(AlgebraicClosure k/k)) (componentGroup k G),
      letI := act
      (∀ (g : Gal(AlgebraicClosure k/k)) x, c (g • x) = g • c x) ∧
      ∃ (hs : IsSmoothRep (pointModule k G))
        (hb : IsSmoothRep (twistModule k (componentGroup k G))),
      letI := hs
      letI := hb
      let B := twistModule k (componentGroup k G)
      let σ := MulDistribMulAction.toMulEquiv (componentGroup k G) frob
      ∃ f : pointModule k G ⟶ B,
        (∀ x : geometricPoints k G, f.hom (Additive.ofMul x) = Additive.ofMul (c x)) ∧
        IsIso (coeffMap f 1) ∧
        ∃ e : Multiplicative (cohomology B 1) ≃* CommGroup.torsion (TwistCoinvariants σ),
          ∀ z : pointCocycles k G,
            (e (Multiplicative.ofAdd ((coeffMap f 1).hom (pointClass k G z).toAdd))).val =
              twistClass σ (c (cocycleValue k G z frob))

end Langlands.Ngo.Counting

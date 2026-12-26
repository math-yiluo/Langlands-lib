import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.IdentityComponent
import Langlands.GroupScheme.Absolute.Borel
import Langlands.GroupScheme.Rational.TorusCentralizer

/-! # Fixed points of a quasi-semisimple automorphism of a connected reductive group -/

universe u

open CategoryTheory AlgebraicGeometry

namespace Langlands.GroupScheme

/-- **Fixed points of a quasi-semisimple automorphism** (Steinberg, *Endomorphisms of linear
algebraic groups*, Mem. Amer. Math. Soc. 80 (1968), §§8–9; Kottwitz–Shelstad, *Foundations
of twisted endoscopy*, Astérisque 255 (1999), Theorem 1.1.A, parts (1), (3) and (4)).
Let `G` be a connected reductive group over an algebraically closed field `K` of
characteristic zero and `α` an automorphism of `G` preserving a Borel pair `(b, t)`.
For every closed subgroup `j : C ⟶ G` representing the all-test fixed subgroup of `α`:
`C` is smooth, its identity component `H = (G^α)°` is connected reductive, and for every
maximal torus `s` of `H` the centralizer in `G` of `s`, viewed in `G`, is represented by a
maximal torus of `G`. -/
def QuasiSemisimpleFixedStatement : Prop :=
  ∀ (K : Type u) [Field K] [IsAlgClosed K] [CharZero K]
    (G : GroupScheme (Spec (CommRingCat.of K))) (hG : IsConnectedReductive G) (α : G ≅ G)
    (B : GroupScheme (Spec (CommRingCat.of K))) (T : CommGroupScheme (Spec (CommRingCat.of K)))
    (b : B ⟶ G) (t : T.toGrp ⟶ G),
    IsBorelPair b t → SubgroupFunctor.range (b ≫ α.hom) = SubgroupFunctor.range b →
      SubgroupFunctor.range (t ≫ α.hom) = SubgroupFunctor.range t →
    ∀ (C : GroupScheme (Spec (CommRingCat.of K))) (j : C ⟶ G),
      (endomorphismFixedSubgroup α.hom).IsRepresentedBy j →
      ∀ hclosed : IsClosedSubgroup j,
      ∃ hC : Smooth C.X.hom,
        letI : Smooth C.X.hom := hC
        letI : IsAffineHom G.X.hom := hG.isAffineHom
        letI : IsClosedImmersion j.hom.hom.left := hclosed
        letI : IsAffineHom C.X.hom := by
          have h : IsAffineHom (j.hom.hom.left ≫ G.X.hom) := inferInstance
          simpa only [Over.w] using h
        IsConnectedReductive (identityComponent C) ∧
          ∀ (S : CommGroupScheme (Spec (CommRingCat.of K)))
            (s : S.toGrp ⟶ identityComponent C), IsMaximalTorus s →
            ∃ (T' : CommGroupScheme (Spec (CommRingCat.of K))) (t' : T'.toGrp ⟶ G),
              IsMaximalTorus t' ∧
                (torusCentralizer (s ≫ identityComponentι C ≫ j)).IsRepresentedBy t'

end Langlands.GroupScheme

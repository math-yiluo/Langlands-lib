import Langlands.Ngo.Local.SpringerMovingFlag

/-! # Coefficient descent for a regular classical Springer flag -/

universe u
open AlgebraicGeometry CategoryTheory Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local
open SpringerFlag

/-- Over a regular Lie element defined over an algebraically closed field,
every fixed flag after extension has a fixed representative over that field. -/
def ClassicalFlagDescentStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ (R Ω : Type u) [Field R] [Field Ω] [Algebra K R] [Algebra K Ω]
      [IsAlgClosed R] [IsAlgClosed Ω] (i : R →ₐ[K] Ω)
      (x : residueTest k K R ⟶ Lie.vectorScheme G), Set.range x.left ⊆ lieRegular p b →
    letI : Algebra k R := Algebra.compHom R (algebraMap k K)
    letI : Algebra k Ω := Algebra.compHom Ω (algebraMap k K)
    ∀ z : residueTest k K Ω ⟶ G.X,
      (∃ w ∈ (SubgroupFunctor.range (principalBorelHom p)).lie Ω,
        b.act z⁻¹ (residueMap k i ≫ x) = Lie.vectorPoints G Ω w) →
      ∃ t : residueTest k K R ⟶ G.X,
        (∃ v ∈ (SubgroupFunctor.range (principalBorelHom p)).lie R,
          b.act t⁻¹ x = Lie.vectorPoints G R v) ∧
        ∃ c : residueTest k K Ω ⟶ (principalBorel p).X,
          (residueMap k i ≫ t)⁻¹ * z = c ≫ (principalBorelHom p).hom.hom

end Langlands.Ngo.Local

#check Langlands.Ngo.Local.ClassicalFlagDescentStatement
#print Langlands.Ngo.Local.ClassicalFlagDescentStatement

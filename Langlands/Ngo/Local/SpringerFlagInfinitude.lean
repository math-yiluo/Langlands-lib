import Langlands.Ngo.Local.SpringerMovingFlag

/-! # A field criterion for motion in a classical Springer fibre -/

universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Local

open SpringerFlag

/-- Over an algebraically closed field, a fixed flag with no representative
over that field exists after extension exactly when the fixed flags over the
original field escape every finite list of cosets. -/
def SpringerFlagInfinitudeStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Field K] [Algebra k K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (R : Type u) [Field R] [Algebra K R] [IsAlgClosed R]
    (x : residueTest k K R ⟶ Lie.vectorScheme G),
    letI : Algebra k R := Algebra.compHom R (algebraMap k K)
    (∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
      (i : R →ₐ[K] Ω) (z : residueTest k K Ω ⟶ G.X), MovingBorel p b x i z) ↔
    ∀ F : Set (residueTest k K R ⟶ G.X), F.Finite →
      ∃ g : residueTest k K R ⟶ G.X,
        (∃ w ∈ (SubgroupFunctor.range (principalBorelHom p)).lie R,
          b.act g⁻¹ x = Lie.vectorPoints G R w) ∧
        ∀ t ∈ F, ¬ ∃ c : residueTest k K R ⟶ (principalBorel p).X,
          t⁻¹ * g = c ≫ (principalBorelHom p).hom.hom

end Langlands.Ngo.Local

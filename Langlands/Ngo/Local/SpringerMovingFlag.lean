import Langlands.Ngo.Local.SpringerFlagDimension

/-! # Moving flags for the residue Lie algebra -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Opposite
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme

namespace Langlands.Ngo.Local
namespace SpringerFlag

variable (k K : Type u) [Field k] [Field K] [Algebra k K]

/-- Test over the ground field via the geometric coefficient field. -/
abbrev residueTest (R : Type u) [Field R] [Algebra K R] : Over (Spec (CommRingCat.of k)) :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k R))

variable {K} {R Ω : Type u} [Field R] [Field Ω] [Algebra K R] [Algebra K Ω]

/-- Change the test field while keeping its structure over the ground field. -/
def residueMap (i : R →ₐ[K] Ω) : residueTest k K Ω ⟶ residueTest k K R :=
  letI : Algebra k R := Algebra.compHom R (algebraMap k K)
  letI : Algebra k Ω := Algebra.compHom Ω (algebraMap k K)
  let j : R →ₐ[k] Ω := { i.toRingHom with commutes' := fun x => i.commutes (algebraMap k K x) }
  (algSpec (CommRingCat.of k)).map (CommAlgCat.ofHom j).op

variable {k} {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]

/-- The conjugate lies in the Borel Lie algebra and the coset of `z` has
no representative over the earlier field. -/
def MovingBorel (p : SplitPinning G) (b : SchemeAction G (Lie.vectorScheme G))
    (x : residueTest k K R ⟶ Lie.vectorScheme G) (i : R →ₐ[K] Ω)
    (z : residueTest k K Ω ⟶ G.X) : Prop :=
  letI : Algebra k Ω := Algebra.compHom Ω (algebraMap k K)
  (∃ w ∈ (SubgroupFunctor.range (principalBorelHom p)).lie Ω,
    b.act z⁻¹ (residueMap k i ≫ x) = Lie.vectorPoints G Ω w) ∧
  ∀ t : residueTest k K R ⟶ G.X,
    ¬ ∃ c : residueTest k K Ω ⟶ (principalBorel p).X,
      (residueMap k i ≫ t)⁻¹ * z = c ≫ (principalBorelHom p).hom.hom

end SpringerFlag
open SpringerFlag

/-- Field formulation of positive dimension for the classical Springer
fibre of a nonregular element. -/
def ClassicalMovingFlagStatement : Prop :=
  ∀ {k K : Type u} [Field k] [Finite k] [Field K] [Algebra k K]
    [Algebra.IsAlgebraic k K] [IsAlgClosed K]
    {G : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom G.X.hom]
    (p : SplitPinning G), GoodCharacteristic k p.base →
    ∀ b : SchemeAction G (Lie.vectorScheme G), Lie.RepresentsAdjoint G b →
    ∀ (R : Type u) [Field R] [Algebra K R] [IsAlgClosed R]
      (x : residueTest k K R ⟶ Lie.vectorScheme G),
      ¬ Set.range x.left ⊆ lieRegular p b →
      ∃ (Ω : Type u) (_ : Field Ω) (_ : Algebra K Ω) (_ : IsAlgClosed Ω)
        (i : R →ₐ[K] Ω) (z : residueTest k K Ω ⟶ G.X), MovingBorel p b x i z

/-- Lifting a classical flag on the residue Lie algebra gives a moving
fixed affine flag. -/
def SpringerMovingFlagStatement : Prop :=
  ClassicalMovingFlagStatement.{u} → NonregularMovingFlagStatement.{u}

end Langlands.Ngo.Local

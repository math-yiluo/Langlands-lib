import Langlands.GroupScheme.FiniteFieldTorsorPoint.PointComponents
import Langlands.GroupScheme.SchemeAction
import Langlands.AlgebraicGeometry.PointTopology.FiniteField
import Langlands.Ngo.Counting.TwistedPoint

/-! # The component average for a scheme with a group scheme action -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupoidCardinality

universe u w

variable (k : Type u) [Field k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
  {X : Over (Spec (CommRingCat.of k))} (a : SchemeAction G.toGrp X)

/-- The action on geometric points obtained by evaluating the action morphism. -/
@[instance_reducible] noncomputable def geometricAction :
    MulAction (geometricPoints k G) (RingPoint k X (AlgebraicClosure k)) where
  smul h x := a.act h x
  one_smul x := a.act_one x
  mul_smul h h' x := a.act_mul h h' x

/-- Geometric Frobenius acting on scheme points over the algebraic closure. -/
noncomputable def pointFrobenius [Finite k] (Y : Over (Spec (CommRingCat.of k))) :
    RingPoint k Y (AlgebraicClosure k) ≃ RingPoint k Y (AlgebraicClosure k) :=
  RingPoint.coefficientEquiv Y (FiniteField.geometricFrobenius k (AlgebraicClosure k))

/-- Naturality of the given action under coefficient change. -/
theorem geometricAction_frobenius [Finite k] :
    letI := geometricAction k G a
    ∀ h x, pointFrobenius k X (h • x) =
      geometricFrobeniusOnPoints k G.toGrp h • pointFrobenius k X x := by
  intro h x
  exact a.naturality
    (ringTestMap k (FiniteField.geometricFrobenius k (AlgebraicClosure k)).toAlgHom) h x

/-- Twisted geometric points of the scheme with changes of trivialization. -/
abbrev SchemeTwists [Finite k] :=
  letI := geometricAction k G a
  TwistedGroupoid (geometricFrobeniusOnPoints k G.toGrp) (pointFrobenius k X)
    (geometricAction_frobenius k G a)

/-- Finiteness and the component average before the cohomological trace comparison. -/
def SchemeAverageStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (CommRingCat.of k)))
    [LocallyOfFiniteType G.X.hom] [QuasiCompact G.X.hom]
    (X : Over (Spec (CommRingCat.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    (a : SchemeAction G.toGrp X),
    letI := geometricAction k G a
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let τ := pointFrobenius k X
    let H := finiteTypeIdentityComponent G.toGrp
    (∀ p : geometricPoints k G, Finite (FixedTwist p τ)) ∧
    ∃ (f : Fintype (componentGroup k G)) (h : IsFinite (SchemeTwists k G a)),
      letI := f
      ∀ (s : componentGroup k G → geometricPoints k G), Function.RightInverse s c →
      ∀ (K : Type w) [Field K] [CharZero K] (κ : componentGroup k G →* Kˣ)
        (hκ : ∀ p, κ (c (σ p)) = κ (c p)),
        (Nat.card (affinePoints H (CommAlgCat.of k k)) : K) *
          weightedCard h (twistWeight σ τ (geometricAction_frobenius k G a) (κ.comp c) hκ) =
        (∑ b, (κ b : K) * (Nat.card (FixedTwist (s b) τ) : K)) /
          (Nat.card (componentGroup k G) : K)

end Langlands.Ngo.Counting

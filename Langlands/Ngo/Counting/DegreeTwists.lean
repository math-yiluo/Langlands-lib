import Langlands.Ngo.Counting.GeometricStabilizer

/-! # The twist groupoid and its weighted mass over finite extensions -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint Langlands.AlgebraicGeometry.PointTopology
open Langlands.GroupoidCardinality

universe u v

variable (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
  {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)

/-- Compatibility of the action with both powers of Frobenius. -/
theorem degreeAction (n : ℕ) :
    letI := geometricAction k G a
    let τ : Equiv.Perm _ := pointFrobenius k X
    let σ := geometricFrobeniusOnPoints k G.toGrp
    ∀ p x, (τ ^ n) (p • x) = (σ ^ n) p • (τ ^ n) x := by
  let _ := geometricAction k G a
  intro τ σ p x
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ', Equiv.Perm.mul_apply, ih, geometricAction_frobenius]
    rfl

/-- Geometric presentation for the extension of degree `n`. -/
abbrev DegreeTwists (n : ℕ) :=
  letI := geometricAction k G a
  let τ : Equiv.Perm _ := pointFrobenius k X
  TwistedGroupoid (geometricFrobeniusOnPoints k G.toGrp ^ n) (τ ^ n) (degreeAction k G a n)

/-- The weighted mass multiplied by the order of the fixed neutral kernel.
The same Frobenius-invariant character evaluates the twists in every degree. -/
def degreeMass [LocallyOfFiniteType G.X.hom] {K : Type v} [Field K]
    (χ : geometricPoints k G →* Kˣ)
    (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
    (n : ℕ) (hf : IsFinite (DegreeTwists k G a n)) : K :=
  letI := geometricAction k G a
  let τ : Equiv.Perm _ := pointFrobenius k X
  let σ := geometricFrobeniusOnPoints k G.toGrp
  (Nat.card (FixedKernel (componentProjection k G) (σ ^ n)) : K) *
    weightedCard hf (twistWeight (σ ^ n) (τ ^ n) (degreeAction k G a n) χ (by
      intro p
      clear hf
      induction n with
      | zero => simp
      | succ n ih => rw [pow_succ', MulAut.mul_apply, hχ, ih]))

/-- A finite scalar extension identifies the degree-one twists of the actual
base change with the corresponding powers on the original geometric points. -/
def DegreeTwistsStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X) (E : Type u) [Field E] [Algebra k E] [Finite E],
    let b := Spec.algebraMap k E
    let GE := (CommGroupScheme.baseChange b).obj G
    let XE := (Over.pullback b).obj X
    let n := Module.finrank k E
    let σ := geometricFrobeniusOnPoints k G.toGrp
    let τ : Equiv.Perm _ := pointFrobenius k X
    ∃ (s : AlgebraicClosure E ≃+* AlgebraicClosure k)
      (aE : SchemeAction GE.toGrp XE)
      (f : geometricPoints E GE ≃* geometricPoints k G)
      (r : RingPoint E XE (AlgebraicClosure E) ≃ RingPoint k X (AlgebraicClosure k)),
      letI := geometricAction k G a
      letI := geometricAction E GE aE
      let j := Spec.map (CommRingCat.ofHom s.toRingHom)
      (∀ t : k, s (algebraMap E (AlgebraicClosure E) (algebraMap k E t)) =
        algebraMap k (AlgebraicClosure k) t) ∧
      aE.hom = Functor.LaxMonoidal.μ (Over.pullback b) G.X X ≫ (Over.pullback b).map a.hom ∧
      (∀ p, (f p).left = j ≫ p.left ≫ Limits.pullback.fst G.X.hom b) ∧
      (∀ x, (r x).left = j ≫ x.left ≫ Limits.pullback.fst X.hom b) ∧
      (∀ p x, r (p • x) = f p • r x) ∧
      (∀ p, f (geometricFrobeniusOnPoints E GE.toGrp p) = (σ ^ n) (f p)) ∧
      (∀ x, r (pointFrobenius E XE x) = (τ ^ n) (r x)) ∧
      (HasQuasiCompactGeometricStabilizers k G a →
        HasQuasiCompactGeometricStabilizers E GE aE) ∧
      ∃ e : SchemeTwists E GE aE ≌ DegreeTwists k G a n,
        (∀ z, (e.functor.obj z).back.point = r z.back.point ∧
          (e.functor.obj z).back.twist = f z.back.twist) ∧
        ∀ z w (h : z ⟶ w), (e.functor.map h).hom = f h.hom

end Langlands.Ngo.Counting

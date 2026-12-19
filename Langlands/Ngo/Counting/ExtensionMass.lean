import Langlands.GroupScheme.Lie.VectorBaseChange
import Langlands.Ngo.Counting.DegreeNeutral
import Langlands.Ngo.Counting.DegreeTwists
import Langlands.Ngo.Counting.QuotientTwists

/-! # Weighted rational quotient counts over finite extensions -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint PresheafTorsor Langlands.GroupoidCardinality

universe u v

/-- The normalized mass of rational quotient objects after extension to `E`.
The weight is required to have the section formula for every identification
of algebraic closures over `k`. -/
def IsExtensionMass (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X)
    {K : Type v} [Field K] (χ : geometricPoints k G →* Kˣ)
    (E : Type u) [Field E] [Algebra k E] [Finite E] (m : K) : Prop :=
  let b := Spec.algebraMap k E
  let GE := (CommGroupScheme.baseChange b).obj G
  let XE := (Over.pullback b).obj X
  letI : SchemeAction GE.toGrp XE := Lie.pullAction b a
  let H := finiteTypeIdentityComponent G.toGrp
  let σ := FiniteField.geometricFrobenius E (AlgebraicClosure E)
  ∃ (h : IsFinite (QuotientObject GE.toGrp XE)) (w : Weight (QuotientObject GE.toGrp XE) K),
    (∀ A, Nonempty (GeoSection E GE A) ∧
      ∀ (x : GeoSection E GE A) (s : AlgebraicClosure E ≃+* AlgebraicClosure k),
        (∀ t : k, s (algebraMap E (AlgebraicClosure E) (algebraMap k E t)) =
          algebraMap k (AlgebraicClosure k) t) →
        ∃ p : geometricPoints k G,
          p.left = Spec.map (CommRingCat.ofHom s.toRingHom) ≫
            (sectionTwist E GE A x σ).left ≫ Limits.pullback.fst G.X.hom b ∧
          w.val A = (χ p : K)) ∧
    m = (Nat.card (affinePoints H (CommAlgCat.of k E)) : K) * weightedCard h w

/-- Rational quotient counts over a finite extension are exactly the masses
computed with the corresponding powers of geometric Frobenius. -/
def ExtensionMassStatement : Prop :=
  ∀ (k : Type u) [Field k] [Finite k] (G : CommGroupScheme (Spec (.of k)))
    [LocallyOfFiniteType G.X.hom] (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom]
    (a : SchemeAction G.toGrp X), HasQuasiCompactGeometricStabilizers k G a →
    ∀ (K : Type v) [Field K] [CharZero K] (χ : geometricPoints k G →* Kˣ)
      (hχ : ∀ p, χ (geometricFrobeniusOnPoints k G.toGrp p) = χ p)
      (E : Type u) [Field E] [Algebra k E] [Finite E]
      (hf : IsFinite (DegreeTwists k G a (Module.finrank k E))) (m : K),
      IsExtensionMass k G a χ E m ↔ m = degreeMass k G a χ hχ (Module.finrank k E) hf

end Langlands.Ngo.Counting

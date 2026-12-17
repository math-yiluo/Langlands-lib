import Langlands.Ngo.Counting.CompactFrobenius
import Langlands.Ngo.Counting.SchemeAverage
import Langlands.GroupScheme.RelativeTranslation

/-! # Component action and Frobenius on geometric compact supports -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Ngo.Counting

open Langlands.GroupScheme GaloisPoint

universe u

private def translationIso {S T : Scheme.{u}} {H : GroupScheme S} {Y : Over S}
    (b : SchemeAction H Y) (f : T ⟶ S) (p : Over.mk f ⟶ H.X) :
    (Over.pullback f).obj Y ≅ (Over.pullback f).obj Y :=
  asIso (b.relativeTranslation f p)

/-- Left translation by a geometric point on the base change of `X`. -/
def geometricTranslation (k : Type u) [Field k] (G : CommGroupScheme (Spec (.of k)))
    {X : Over (Spec (.of k))} (a : SchemeAction G.toGrp X) (p : geometricPoints k G) :
    (geometricBaseChange k (AlgebraicClosure k)).obj X ≅
    (geometricBaseChange k (AlgebraicClosure k)).obj X :=
  translationIso a (Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k)))) p

/-- The geometric pullback operator of the left translation by `p`. -/
def compactTranslation (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) {X : Over (Spec (.of k))}
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    (a : SchemeAction G.toGrp X) (i : ℤ) (p : geometricPoints k G) :
    Module.End (PadicAlgCl ℓ)
      (compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i) :=
  compactMap ℓ i (geometricTranslation k G a p).hom

/-- Translation pullback factors through the group of components, and
geometric Frobenius acts on the resulting operators by conjugation. -/
def CompactTranslationStatement : Prop :=
  ∀ (ℓ : ℕ) [Fact ℓ.Prime] (k : Type u) [Field k] [Finite k]
    [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
    (G : CommGroupScheme (Spec (.of k))) [LocallyOfFiniteType G.X.hom]
    (X : Over (Spec (.of k))) [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (a : SchemeAction G.toGrp X) (i : ℤ),
    let F := compactFrobenius ℓ X i
    let c := componentProjection k G
    let σ := geometricFrobeniusOnPoints k G.toGrp
    Function.Bijective F ∧
    ∃ ρ : componentGroup k G →* Module.End (PadicAlgCl ℓ)
        (compactGroup ℓ ((geometricBaseChange k (AlgebraicClosure k)).obj X) i),
      ∀ p : geometricPoints k G,
        ρ (c p) = compactTranslation ℓ k G a i p ∧ F * ρ (c p) = ρ (c (σ p)) * F

end Langlands.Ngo.Counting

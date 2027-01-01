import Langlands.GroupScheme.Dynamic.Basic
import Langlands.GroupScheme.Rational.TitsNormalizer
import Langlands.GroupScheme.Reductive.RootDatumSubgroupCoroots

/-! # Standard Levi with inherited simple-root maps -/

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

open GroupScheme

universe u v r s

/-- Realize a based subsystem as a standard Levi of a split pinned group and restrict the
    torus and the normalized simple-root homomorphisms to this Levi. -/
def LeviStandardPinningStatement : Prop :=
  ∀ {X Y : Type s} [AddCommGroup X] [AddCommGroup Y]
    {I : Type v} {J : Type r} [Finite I] [Finite J]
    (P : RootDatum I X Y) (R : RootDatum J X Y) [P.IsReduced] [R.IsReduced]
    (e : SameTorusRootDatumEmbedding R P) (a : P.Base) (b : R.Base),
    P.toLinearMap = R.toLinearMap → (∀ i ∈ a.support, e.index i ∈ b.support) →
    ∀ {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
      [IsAffineHom G.X.hom] (p : SplitPinning G) (f : RootPairing.Equiv p.rootDatum R),
      (∀ i, i ∈ p.base.support ↔ f.indexEquiv i ∈ b.support) →
      ∃ ν : cocharacterLattice p.torus,
        (∀ i ∈ p.base.support, 0 ≤ p.rootDatum.root' i ν) ∧
        (∀ i, p.rootDatum.root' i ν = 0 ↔ f.indexEquiv i ∈ Set.range e.index) ∧
        ∃ (M : GroupScheme (Spec (CommRingCat.of k))) (_ : IsAffineHom M.X.hom)
          (j : M ⟶ G) (q : SplitPinning M) (t : q.torus ≅ p.torus)
          (g : RootPairing.Equiv q.rootDatum P),
          IsClosedSubgroup j ∧
          (Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)).IsRepresentedBy j ∧
          (∀ ζ : cocharacterLattice p.torus,
            (∀ i, p.rootDatum.root' i ζ = 0 ↔ p.rootDatum.root' i ν = 0) →
            Dynamic.centralizer (CommGroupScheme.groupHom ζ ≫ p.inclusion) =
              Dynamic.centralizer (CommGroupScheme.groupHom ν ≫ p.inclusion)) ∧
          q.inclusion ≫ j = CommGroupScheme.groupHom t.hom ≫ p.inclusion ∧
          (∀ χ : characterLattice p.torus, g.weightMap (t.hom ≫ χ) = f.weightMap χ) ∧
          (∀ i, i ∈ q.base.support ↔ g.indexEquiv i ∈ a.support) ∧
          ∀ i : q.base.support, ∃ c : p.base.support,
            f.indexEquiv c = e.index (g.indexEquiv i) ∧
            (q.normalizedSimpleRootParametrizations i).hom ≫ j =
              (p.normalizedSimpleRootParametrizations c).hom

end Langlands.Endoscopy.Cover

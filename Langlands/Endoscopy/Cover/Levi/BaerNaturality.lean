import Langlands.Endoscopy.Cover.Levi.Baer
import Langlands.Endoscopy.Cover.Levi.Reduction

/-! # Naturality of the disjoint union comparison -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Langlands.GroupTheory
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover

universe u r s v r' s' v'

namespace CoverDatum

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {R : Type v} {R' : Type v'} [Finite R] [Finite R']
  (D : CoverDatum F K S R) (E : CoverDatum F K T R') (f : S ⟶ T)
  (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet)

/-- Map on rational points of a torus morphism. -/
abbrev baerPoints : Lie.AffinePoints S.toGrp F →* Lie.AffinePoints T.toGrp F :=
  GroupScheme.affinePointsTarget S.toGrp (CommGroupScheme.groupHom f) (CommAlgCat.of F F)

/-- The singleton-fibre case of (5.5.1) on labels. -/
def PullsLabels : Prop :=
  ∀ a, (CommGroupScheme.baseChange (algebraBaseMap F K)).map f ≫ E.label (π a) = D.label a

variable [TopologicalSpace F] [TopologicalSpace K]

/-- The lift of a torus map obtained by carrying each coordinate to its new index. -/
structure BaerTransport where
  map : D.DoubleCover →ₜ* E.DoubleCover
  sign : ∀ a, map (D.inl a) = E.inl a
  base : ∀ x, E.projection (map x) = baerPoints f (D.projection x)
  tuple : ∀ p : D.FullTuple, ∃ q : E.FullTuple,
    q.1 = p.1 ∧ q.2.val.1 = baerPoints f p.2.val.1 ∧
    (∀ a, q.2.val.2 (π a) = p.2.val.2 a) ∧ map (D.present p) = E.present q

variable {D E f π}

/-- Over the identity the lift is itself a topological isomorphism.
In general it identifies the source with the pulled back cover. -/
def BaerTransport.Cartesian (g : D.BaerTransport E f π) : Prop :=
  ∃ e : D.DoubleCover ≃ₜ* Pullback E.projection (baerPoints f),
    ∀ x, (e x).val = (g.map x, D.projection x)

end CoverDatum

open CoverDatum

/-- Lifts for bijective signed reductions, the reindexing case, and compatibility
with the map on Baer sums of the two lifted homomorphisms. -/
def BaerNaturalityStatement : Prop :=
  ∀ {F K : Type u} [NontriviallyNormedField F] [LocallyCompactSpace F]
    [NormedField K] [NormedAlgebra F K] [FiniteDimensional F K] [IsGalois F K]
    {S T : CommGroupScheme (Spec (CommRingCat.of F))} (_ : IsTorus S.toGrp) (_ : IsTorus T.toGrp),
    (∀ {R : Type v} {R' : Type v'} [Finite R] [Finite R']
      (D : CoverDatum F K S R) (E : CoverDatum F K T R') (f : S ⟶ T)
      (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet),
      Function.Injective π → (D.IsReduction E f π ↔ D.PullsLabels E f π) ∧
      (D.PullsLabels E f π → D.IsDoubleCover → E.IsDoubleCover →
        ∃! g : D.BaerTransport E f π, g.Cartesian)) ∧
    (∀ {R : Type v} {R' : Type v'} [Finite R] [Finite R']
      (D : CoverDatum F K S R) (E : CoverDatum F K S R')
      (π : AdmissibleSet.Reduction D.toAdmissibleSet E.toAdmissibleSet),
      Function.Injective π → (∀ a, E.label (π a) = D.label a) →
      D.IsDoubleCover → E.IsDoubleCover →
      ∃ (g : D.BaerTransport E (𝟙 S) π) (w : D.DoubleCover ≃ₜ* E.DoubleCover), ∀ x, w x = g.map x) ∧
    ∀ {I : Type r} {J : Type s} {R : Type v} {I' : Type r'} {J' : Type s'} {R' : Type v'}
      [Finite I] [Finite J] [Finite R] [Finite I'] [Finite J'] [Finite R']
      {A : CoverDatum F K S I} {B : CoverDatum F K S J} {D : CoverDatum F K S R}
      {A' : CoverDatum F K T I'} {B' : CoverDatum F K T J'} {D' : CoverDatum F K T R'}
      {e : (I ⊕ J) ≃ R} {e' : (I' ⊕ J') ≃ R'}
      {hA : A.IsDoubleCover} {hB : B.IsDoubleCover} {hD : D.IsDoubleCover}
      {hA' : A'.IsDoubleCover} {hB' : B'.IsDoubleCover} {hD' : D'.IsDoubleCover}
      (c : A.BaerComparison B D e hA hB hD) (c' : A'.BaerComparison B' D' e' hA' hB' hD')
      {f : S ⟶ T} {i : AdmissibleSet.Reduction A.toAdmissibleSet A'.toAdmissibleSet}
      {j : AdmissibleSet.Reduction B.toAdmissibleSet B'.toAdmissibleSet}
      {k : AdmissibleSet.Reduction D.toAdmissibleSet D'.toAdmissibleSet}
      (a : A.BaerTransport A' f i) (b : B.BaerTransport B' f j) (d : D.BaerTransport D' f k),
      (∀ x, k (e (.inl x)) = e' (.inl (i x))) → (∀ y, k (e (.inr y)) = e' (.inr (j y))) →
      let m := baerSumMap (A.extension hA) (B.extension hB)
        (A.extension_central hA) (B.extension_central hB)
        (A'.extension hA') (B'.extension hB') (A'.extension_central hA') (B'.extension_central hB')
        a.map.toMonoidHom b.map.toMonoidHom (MonoidHom.id _) (baerPoints f)
        a.sign b.sign a.base b.base
      Continuous m ∧ ∀ x, d.map (c.equiv x) = c'.equiv (m x)

end Langlands.Endoscopy.Cover

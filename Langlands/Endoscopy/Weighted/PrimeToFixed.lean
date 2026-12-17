import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.GroupScheme.EndomorphismFixedSubgroup
import Langlands.GroupScheme.Rational.CrossTorusLieTransport
import Langlands.GroupScheme.Rational.Characters

/-! # The connected fixed group of a prime-to-residue-characteristic automorphism -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped CategoryTheory.MonObj ValuativeRel

namespace Langlands.Endoscopy.Weighted

open GroupScheme CharZeroLocalField Langlands.AlgebraicGeometry.PointTopology

universe u

/-- A connected open subgroup of the group representing `Z` on every test scheme.
The open immersion is a group morphism, so the open subgroup contains the identity. -/
def IsNeutralRepresentative {F : Type u} [Field F]
    {G D : GroupScheme (Spec (CommRingCat.of F))} (Z : SubgroupFunctor G) (i : D ⟶ G) : Prop :=
  ConnectedSpace D.X.left ∧ ∃ (C : GroupScheme (Spec (CommRingCat.of F)))
    (f : C ⟶ G) (j : D ⟶ C), Z.IsRepresentedBy f ∧ IsOpenImmersion j.hom.hom.left ∧ j ≫ f = i

/-- The connected centralizer of a twisted point inducing `α`. -/
def IsConnectedFixed {F : Type u} [Field F] {G D : GroupScheme (Spec (CommRingCat.of F))}
    (α : Aut G) (i : D ⟶ G) : Prop :=
  IsNeutralRepresentative (endomorphismFixedSubgroup α.asIso.hom) i

/-- The fixed group has a reductive neutral component, its Lie algebra is precisely
the fixed subspace and all topologically unipotent fixed points lift to it. -/
def PrimeToFixedStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (G : GroupScheme (Spec (CommRingCat.of F))) (hG : IsConnectedReductive G),
    letI : IsAffineHom G.X.hom := hG.isAffineHom
    letI : IsAffine G.X.left := isAffine_of_isAffineHom G.X.hom
    letI : TopologicalSpace (rationalPoints G) := rationalPointTopology F G.X
    WaldspurgerGroupBound F G →
    ∀ (α : Aut G) (m : ℕ), 0 < m → (residueChar F).Coprime m → α ^ m = 1 →
    (∃ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i) ∧
    ∀ (D : GroupScheme (Spec (CommRingCat.of F))) (i : D ⟶ G), IsConnectedFixed α i →
    IsClosedSubgroup i ∧ ∃ hD : IsConnectedReductive D,
      letI : IsAffineHom D.X.hom := hD.isAffineHom
      letI : IsAffine D.X.left := isAffine_of_isAffineHom D.X.hom
      letI : TopologicalSpace (rationalPoints D) := rationalPointTopology F D.X
      let σ := Lie.targetEquiv α.asIso F
      let j := rationalPoints.map i
      IsClosedEmbedding j ∧ σ.toLinearMap ^ m = 1 ∧
      LinearMap.range (Lie.targetMapLinear i F) = LinearMap.ker (1 - σ.toLinearMap) ∧
      ∀ g : rationalPoints G, IsTopUnipotent (residueChar F) g →
        (rationalPoints.map α.asIso.hom g = g ↔
          ∃ u, IsTopUnipotent (residueChar F) u ∧ j u = g)

end Langlands.Endoscopy.Weighted

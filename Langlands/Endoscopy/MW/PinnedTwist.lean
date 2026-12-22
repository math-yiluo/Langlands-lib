import Langlands.Endoscopy.SimultaneousTransfer.Source
import Langlands.GroupScheme.Reductive.AbsoluteStarAction
import Langlands.GroupScheme.Reductive.PinnedAutomorphismGroupProof
import Langlands.GroupScheme.Adjoint.ExistenceProof
import Langlands.GroupScheme.Torus.RelativeCentralizerReductiveProof

/-! # The pinned automorphism of a twisted space -/

noncomputable section
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.MW
open SimultaneousTransfer

universe u

variable {F : Type u} [Field F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom]

/-- A geometric pinning with maximal torus defined over the base. -/
def geometricPinning (hG : IsConnectedReductive G) : GaloisPinningData F (AlgebraicClosure F) G := by
  have := hG.smooth
  let h := maximalTorusExistence F G
  let T := h.choose
  let i := h.choose_spec.choose
  have hi : IsMaximalTorus i := h.choose_spec.choose_spec
  exact GaloisPinningData.ofSplittingField hG T i hi (AlgebraicClosure F)
    (hi.1.baseChange (K := AlgebraicClosure F)).isRelativeTorus.isSplitTorus_of_isAlgClosed

/-- Projection in the split exact sequence of the pinned automorphism group. -/
def pinningProjection (p : SplitPinning G) : Aut G →* p.basedRootDatumAut :=
  let h := adjointQuotientExistence F G p.isConnectedReductive
  (pinnedAutomorphismGroup F G h.choose p h.choose_spec.choose
    h.choose_spec.choose_spec).choose_spec.choose

variable (d : GaloisPinningData F (AlgebraicClosure F) G)

local instance geometricAffine :
    IsAffineHom ((GroupScheme.baseChange (toAlgebraicClosure F)).obj G).X.hom := by
  change IsAffineHom (CategoryTheory.Limits.pullback.snd G.X.hom (toAlgebraicClosure F))
  infer_instance

/-- The based action $\theta^*$ of a rational chart automorphism. -/
def pinnedTwist (θ : G ≅ G) : d.toSplitPinning.basedRootDatumAut :=
  pinningProjection d.toSplitPinning
    (Aut.of ((GroupScheme.baseChange (toAlgebraicClosure F)).mapIso θ))

/-- Characterization by the pinning-preserving translate, independence of the
origin, compatibility with the star action and the finite-order criterion. -/
def PinnedTwistStatement : Prop :=
  ∀ {F : Type u} [Field F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    (d : GaloisPinningData F (AlgebraicClosure F) G) (θ : G ≅ G),
    let p := d.toSplitPinning
    let B := GroupScheme.baseChange (toAlgebraicClosure F)
    (∀ a : p.basedRootDatumAut,
      (∃ x : rationalPoints (B.obj G), B.mapIso θ ≪≫ (B.obj G).innerIso x =
        (p.basedRootDatumAutLift a).asIso) ↔ a = pinnedTwist d θ) ∧
    (∀ x, pinnedTwist d (adjointAt θ x) = pinnedTwist d θ) ∧
    (∀ (x : rationalPoints (B.obj G)) (τ : p.torus ≅ p.torus),
      p.inclusion ≫ (B.mapIso θ ≪≫ (B.obj G).innerIso x).hom =
        CommGroupScheme.groupHom τ.hom ≫ p.inclusion →
      (∀ χ : characterLattice p.torus, χ ∈ p.rootDatum.root '' p.base.support ↔
        τ.inv ≫ χ ∈ p.rootDatum.root '' p.base.support) →
      ∀ χ : characterLattice p.torus, (pinnedTwist d θ).val.weightMap χ = τ.inv ≫ χ) ∧
    (∀ σ, Commute (pinnedTwist d θ) (d.starAction σ)) ∧
    (FiniteGeometricOuterOrder θ ↔ ∃ n : ℕ, 0 < n ∧ pinnedTwist d θ ^ n = 1) ∧
    (∀ φ : G ≅ G, pinnedTwist d (θ ≪≫ φ) = pinnedTwist d φ * pinnedTwist d θ) ∧
    pinnedTwist d (Iso.refl G) = 1

end Langlands.Endoscopy.MW

import Langlands.Stabilization.Global.JointTensor
import Langlands.Stabilization.Global.HeckeFamily

/-! # Orbital product formulas for localization -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
  {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}

/-- The joint orbital map on pure tensors and the finite orbital maps on
selected places. No density condition on pure tensors is needed. -/
structure HeckeData.GroupsRows {R : Type r} (h : ∀ v, Sum.inl v ∈ S)
    (joint : D.infiniteTests τ →ₗ[ℂ] (R → ℂ))
    (finite : ∀ p : FinitePlace F, D.localTests τ (.inr p) →ₗ[ℂ] (R → ℂ))
    (row : ∀ v : S, D.localTests τ v.val →ₗ[ℂ] (R → ℂ)) : Prop where
  infinite : ∀ (f : ∀ v : S, D.localTests τ v.val) (x : D.infiniteTests τ),
    x.val = HeckeData.jointFactor h f → ∀ j,
    joint x j = ∏ v : InfinitePlace F, row ⟨.inl v,h v⟩ (f ⟨.inl v,h v⟩) j
  place : ∀ p : finitePlacesIn S, finite p.val = row (selectedFinite S p)

namespace FamilySystem

/-- Vanishing of orbital transfer at a given level off the chosen set. -/
def InactiveAt (A : FamilySystem.{u,i,r} D L a)
    (K : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p)))
    (T : Finset (FinitePlace F)) (U : Finset A.E) : Prop :=
  ∀ g : D.space, g.val ∈ D.atLevel K T → ∀ e ∉ U, A.transfer e g = 0

variable {A : FamilySystem.{u,i,r} D L a} {U : Finset A.E}

namespace ProductData
variable (B : A.ProductData τ S U)

/-- Agreement of normalizations between the product over places and the
restricted product with a joint archimedean factor. -/
structure Refines (e : U) (R : A.ProductRows e.val τ) : Prop where
  source : HeckeData.GroupsRows B.infinity R.joint.transfer (fun p => (R.place p).transfer)
    (fun v => (B.row v e).transfer)
  target : HeckeData.GroupsRows B.infinity R.joint.stable (fun p => (R.place p).stable)
    (fun v => (B.row v e).stable)
  weight : B.weight e = R.weight
  sourceUnit : ∀ p ∉ finitePlacesIn S, B.sourceUnit e p = R.sourceUnit p
  targetUnit : ∀ p ∉ finitePlacesIn S, B.targetUnit e p = R.stableUnit p

/-- The same restricted product formulas as for lifting and the unit
fundamental lemma, required at this set of places for each active datum. -/
def RestrictedFormulas : Prop :=
  ∀ e : U, ∃ (M : D.ProductLevels) (N : (A.H e.val).ProductLevels)
    (R : A.ProductRows e.val τ), M.K = B.source.K ∧ N.K = (B.target e).K ∧
    B.Refines e R ∧ R.Factors M N (finitePlacesIn S) ∧
    ∀ p ∉ finitePlacesIn S, R.sourceUnit p = R.stableUnit p

end ProductData
end FamilySystem

/-- Derivation of the orbital hypotheses for assembled compatible families
and the level vanishing supplied by an admissible Hecke system. -/
def OrbitalProductsStatement : Prop :=
  JointTensorStatement → HeckeFamilyProductStatement.{0,0,0} → PlaceTestsStatement →
  (∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {W : Type u} [Group W] [TopologicalSpace W]
    {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n} {D : HeckeData F G}
    {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}
    {A : FamilySystem.{u,i,r} D L a} {U : Finset A.E} (B : A.ProductData τ S U),
    B.source.TwistPreserves → A.InactiveAt B.source.K (finitePlacesIn S) U →
    B.RestrictedFormulas → B.Factors) ∧
  ∀ {F : Type} [Field F] [NumberField F] {X : HeckeStage F} {E : Type i}
    {W : Type u} [Group W] [TopologicalSpace W] {L : TwistedMatrixLGroup W}
    {a : W → ComplexGL L.n} (H : HeckeSystem X E) (datum : E → EndoscopicDatum L a)
    (ell : ∀ e, (datum e).IsElliptic) (σ : ∀ e, HeckeData.Symmetries F (H.Y e).G),
    H.Admissible → ∀ (T : Finset (FinitePlace F)) (U : Finset E), X.V ⊆ T → H.active T ⊆ U →
    (H.family datum ell σ).InactiveAt X.U.K T U

end Langlands.Stabilization.Global

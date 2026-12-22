import Langlands.Stabilization.Global.FamilyLifting
import Langlands.Stabilization.Global.SupplementaryTraces

/-! # Products of local compatible families -/

noncomputable section
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Endoscopy.Parameter Langlands.Endoscopy.Data

namespace Langlands.Stabilization.Global

universe u i r

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)}

def finitePlacesIn (S : Finset (Place F)) : Finset (FinitePlace F) :=
  S.preimage Sum.inr (fun _ _ _ _ h => Sum.inr.inj h)

namespace HeckeData

/-- A test with the prescribed unit on the complementary factor, and
closure under replacing one component at a time inside `S`. -/
structure ProductAt (D : HeckeData F G) (τ : Symmetries F G) (S : Finset (Place F)) where
  K : ∀ p : FinitePlace F, OpenSubgroup (PlaceGroupPoints F G (.inr p))
  split : ∀ v : S, D.Splits τ v.val
  unit : ∃ h : D.symmetric τ, ∀ x ∈ awayKernel F G S,
    h.val x = D.outsideValue K (finitePlacesIn S) x

namespace ProductAt
variable (M : D.ProductAt τ S)

def tensor (f : ∀ v : S, D.localTests τ v.val) (x : AdelicGroupPoints F G) : ℂ :=
  (∏ v : S, (f v).val (atPlace F G v.val x)) * D.outsideValue M.K (finitePlacesIn S) x

/-- A symmetric representative with a one-place decomposition at each
place of the finite set, retaining the specified local input. -/
structure Represents (f : ∀ v : S, D.localTests τ v.val) (g : D.symmetric τ) : Prop where
  value : g.val = M.tensor f
  place : ∀ v : S, ∃ h : D.awayTests τ v.val,
    g = D.prodAt τ v.val (M.split v) (f v) h

end ProductAt
end HeckeData

variable {W : Type u} [Group W] [TopologicalSpace W]
  {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}

namespace FamilySystem

/-- Local rows on the same global regular indices at all active coordinates.
The source and target products have the same change of measure. -/
structure ProductData (A : FamilySystem.{u,i,r} D L a) (τ : HeckeData.Symmetries F G)
    (S : Finset (Place F)) (U : Finset A.E) where
  infinity : ∀ v, Sum.inl v ∈ S
  source : D.ProductAt τ S
  target : ∀ e : U, (A.H e.val).ProductAt (A.σ e.val) S
  row : ∀ (v : S) (e : U), OrbitalPair (D.localTests τ v.val)
    ((A.H e.val).localTests (A.σ e.val) v.val) (A.Regular e.val)
  sourceUnit : ∀ e : U, FinitePlace F → A.Regular e.val → ℂ
  targetUnit : ∀ e : U, FinitePlace F → A.Regular e.val → ℂ
  weight : ∀ e : U, A.Regular e.val → ℂ

namespace ProductData
variable {A : FamilySystem.{u,i,r} D L a} {U : Finset A.E} (B : A.ProductData τ S U)

/-- Global orbital product formulas, the unit fundamental lemma and
vanishing of the transfer to inactive data. -/
structure Factors : Prop where
  inactive : ∀ (g : D.space) f, g.val = B.source.tensor f →
    ∀ e ∉ U, A.transfer e g = 0
  units : ∀ (e : U) p, p ∉ finitePlacesIn S → B.sourceUnit e p = B.targetUnit e p
  source : ∀ (g : D.space) f, g.val = B.source.tensor f →
    ∀ (e : U) j, ∃ b : ℂ, HasProd
      (fun p : {p // p ∉ finitePlacesIn S} => B.sourceUnit e p.val j) b ∧
      A.transfer e.val g j = B.weight e j * (∏ v, (B.row v e).transfer (f v) j) * b
  target : ∀ (e : U) (g : A.Test e.val) f, g.val = (B.target e).tensor f →
    ∀ j, ∃ b : ℂ, HasProd
      (fun p : {p // p ∉ finitePlacesIn S} => B.targetUnit e p.val j) b ∧
      A.imageAt e.val g j = B.weight e j * (∏ v, (B.row v e).stable (f v) j) * b

/-- At a place the source must work simultaneously for all active data. -/
def Local (v : S) (g : ∀ e : U, (A.H e.val).localTests (A.σ e.val) v.val) : Prop :=
  ∃ f : D.localTests τ v.val, ∀ e, (B.row v e).transfer f = (B.row v e).stable (g e)

structure Assembles (g : ∀ (v : S) (e : U), (A.H e.val).localTests (A.σ e.val) v.val)
    (Y : A.Fam) : Prop where
  inactive : ∀ e ∉ U, A.member e Y = 0
  active : ∀ e : U, (B.target e).Represents (fun v => g v e) (A.member e.val Y)

end ProductData
end FamilySystem

/-- Restricted products in the global comparison, including the factor at
any distinguished place of a decomposable family. -/
def HeckeFamilyProductStatement : Prop :=
  PlaceTestsStatement →
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
    {D : HeckeData F G} {τ : HeckeData.Symmetries F G} {S : Finset (Place F)},
    (∀ (M : D.ProductAt τ S) f, ∃! g, M.Represents f g) ∧
    ∀ {W : Type u} [Group W] [TopologicalSpace W]
      {L : TwistedMatrixLGroup W} {a : W → ComplexGL L.n}
      {A : FamilySystem.{u,i,r} D L a} {U : Finset A.E}
      (B : A.ProductData τ S U), B.Factors →
      ∀ g, (∀ v, B.Local v (g v)) → ∃! Y, B.Assembles g Y

end Langlands.Stabilization.Global

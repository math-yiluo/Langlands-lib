import Langlands.Endoscopy.Weighted.RegularLieComparison
import Langlands.Endoscopy.Weighted.CentralProjection.ParameterTowerProof
import Langlands.Endoscopy.Weighted.LocalOrbit

/-! # Stable Lie towers over the proper elliptic parameters -/

noncomputable section
namespace Langlands.Endoscopy.Weighted

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme
open Nonstandard Langlands.Ngo.Nonstandard CentralProjection
open scoped CategoryTheory.MonObj

universe a x y g u v w i j l

namespace InducedLieDiagram

variable {A : BasedDatum.{a,x,y}} {Γ : Type g} [Group Γ] [Finite Γ]
  (r : Γ →* A.datum.Aut) (S : Set A.I)

/-- The complete recursion starting with the trivial Levi datum, before
restricting the set of subsystems. -/
def full : StableTower (Node S) :=
  (originalSystem A r).tower ((parameterTower.{a,y,0}.1 (originalSystem A r) S).1)

/-- Keep only subsystems which occur along a chain of proper elliptic lifts. -/
abbrev Occurring := {R : Node S // Relation.ReflTransGen
  (fun U V : Node S => ∃ s : (full r S).proper U, (full r S).child U s = V)
  ⟨Set.univ, Set.subset_univ S⟩ R}

def root : Occurring r S := ⟨_, Relation.ReflTransGen.refl⟩

/-- Distinct lift classes with the same child still index distinct summands. -/
def tower : StableTower (Occurring r S) where
  dim i := (full r S).dim i.val
  proper i := (full r S).proper i.val
  finite i := (full r S).finite i.val
  child i s := ⟨(full r S).child i.val s, i.property.tail ⟨s, rfl⟩⟩
  decrease i s := (full r S).decrease i.val s
  index i s := (full r S).index i.val s
  nonzero i s := (full r S).nonzero i.val s

end InducedLieDiagram

/-- Realizations of the successive dual centralizer subsystems in based data,
with compatible restriction of the regular Levi parameter. -/
structure InducedLieDiagram {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    (r : Γ →* A.datum.Aut) (S : Set A.I) where
  levi : IsLevi A r S
  H : InducedLieDiagram.Occurring r S → BasedDatum.{a,x,y}
  action : ∀ i, Γ →* (H i).datum.Aut
  T : ∀ i, Set (H i).I
  inducedLevi : ∀ i, IsLevi (H i) (action i) (T i)
  restrict : ∀ i, ParameterRestriction r (action i) S (T i)
  roots : ∀ i, (H i).I ≃ i.val.val
  leviRoots : ∀ i j, j ∈ T i ↔ (roots i j).val ∈ S
  weight : ∀ i j, (restrict i).e ((H i).datum.root j) = A.datum.root (roots i j).val
  coweight : ∀ i j χ, (H i).datum.toLinearMap χ ((H i).datum.coroot j) =
    A.datum.toLinearMap ((restrict i).e χ) (A.datum.coroot (roots i j).val)

namespace InducedLieDiagram

variable {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
  {r : Γ →* A.datum.Aut} {S : Set A.I} (D : InducedLieDiagram r S)
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {π : UnramifiedQuotient F Γ}

/-- The local unit families are evaluated at the restricted parameters.
At a fixed parameter all stabilizers are identified with a single torus. -/
structure Realization (D : InducedLieDiagram r S) (π : UnramifiedQuotient F Γ) where
  units : ∀ i, LieUnitFamily.{v,w,i,j,l,_,_,_,_,_} π (D.action i) (D.T i)
  standard : ∀ i b, ((units i).measures b).Standard
  X : RegularParameter π r S → ToralPoint A (SeparableClosure F)
  orbit : ∀ b, toralOrbit S (X b) = b.val
  T : RegularParameter π r S → CommGroupScheme (Spec (CommRingCat.of F))
  [affine : ∀ b, IsAffine (T b).X.left]
  hT : ∀ b, IsTorus (T b).toGrp
  e : ∀ b, A.X ≃ₗ[ℤ] geometricCharacters (T b)
  chart : ∀ b, ToralChart S r π.proj (X b) (e b)
  hausdorff : ∀ i b, T2Space ((units i).data b).G
  regular : ∀ i b, ((units i).data b).dg.Regular
  right : ∀ i b, ((units i).data b).dg.IsMulRightInvariant
  ident : ∀ b i, ((units i).data ((D.restrict i).map b)).TorusIdentifications (T b)

attribute [instance] Realization.affine

/-- Stable subtraction with the fixed centre indices, using the restricted
parameter and the same centralizer at every term. -/
def Realization.atParameter {D : InducedLieDiagram r S} (X : D.Realization π)
    (b : RegularParameter π r S) : RegularLieTower b where
  X := X.X b
  orbit := X.orbit b
  T := X.T b
  hT := X.hT b
  e := X.e b
  chart := X.chart b
  sums := {
    Index := Occurring r S
    tower := tower r S
    data := fun i => (X.units i).data ((D.restrict i).map b)
    hausdorff := fun i => X.hausdorff i _
    regular := fun i => X.regular i _
    right := fun i => X.right i _
    ident := X.ident b }
  root := root r S

end InducedLieDiagram

/-- Reduction to comparisons with standard compact measures for the individual
induced groups at integral regular parameters. -/
def InducedLieTowerStatement {A : BasedDatum} {Γ : Type*} [Group Γ] [Finite Γ]
    {r : Γ →* A.datum.Aut} {S : Set A.I} {D : InducedLieDiagram r S}
    {k : Type*} [Field k] [Finite k] {π₀ : Gal(AlgebraicClosure k/k) →* Γ}
    {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {L : Type*} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
    {π : UnramifiedQuotient F Γ} {π' : UnramifiedQuotient L Γ}
    (P : LabelField π₀ π) (Q : LabelField π₀ π')
    (X : D.Realization π) (Y : D.Realization π') (N : ℕ) : Prop :=
  WaldspurgerGood N (ringChar k) → Module.finrank ℤ A.X ≤ N →
  ((∀ i, (X.units i).Supported) → ∀ b, (X.atParameter b).Supported) ∧
  ((∀ i, (Y.units i).Supported) → ∀ c, (Y.atParameter c).Supported) ∧
  (∀ b c, RegularParameter.Matches P Q b c → ∀ i,
    Module.finrank ℤ (D.H i).X ≤ N ∧
    RegularParameter.Matches P Q ((D.restrict i).map b) ((D.restrict i).map c)) ∧
  ((∀ i b c, RegularParameter.Matches P Q b c → b.Integral → c.Integral →
    (X.units i).Compared (Y.units i) (Nat.card k) b c (fun _ => 1) (fun _ => 1)) →
    RegularLieTower.OrdinaryComparison P Q X.atParameter Y.atParameter)

end Langlands.Endoscopy.Weighted

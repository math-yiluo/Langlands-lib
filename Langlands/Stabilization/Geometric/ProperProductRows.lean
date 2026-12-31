import Langlands.Stabilization.Geometric.AddedGeneratorTransfer

/-! # Proper rows on a specified enlarged auxiliary group -/

noncomputable section
open Langlands.Global Langlands.Endoscopy.Global
open scoped Classical CategoryTheory.MonObj
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3400000

namespace Langlands.Stabilization.Geometric

open CoefficientCase GeometricRange PlaceProjection GlobalCentralTorus.UnramifiedProduct.Indexed

variable {F : Type} [Field F] [NumberField F] [DecidableEq (Place F)]
    {W : Finset (Place F)} {A : CoefficientCase.{0,0,0,0} F}

/-- A proper representative over the original set and its realization at
the enlarged level, with both indexed products and the auxiliary families. -/
structure ProperProduct (W : Finset (Place F)) where
  S : Setting F
  Z : GlobalCentralTorus S.G
  ζ : Z.Character
  V : Finset (Place F)
  T : GeometricTests ζ V
  D : DistributionBasis ζ V T
  U : GeometricTests ζ W
  E : DistributionBasis ζ W U
  c : ProperClass S V
  R : RealizedTransfer D c
  B : R.Level E
  P : GlobalCentralTorus.UnramifiedProduct D E
  Q : GlobalCentralTorus.UnramifiedProduct R.basis B.basis
  I : P.Indexed
  J : Q.Indexed
  C : CoefficientFamilies.{0,0,0,0} D
  L : CoefficientFamilies.{0,0,0,0} E
  original : CoefficientFamilies.{0,0,0,0} R.basis
  enlarged : CoefficientFamilies.{0,0,0,0} B.basis
  u : P.tests
  v : Q.tests
  realizes : B.Realizes P Q u v
  localTransfer : R.data.matrix.LocalTransfer
  surj : Function.Surjective R.src
  rowsV : R.ProductRows
  rowsW : (B.entry P.subset).ProductRows
  dimension : Realization.DerivedDimensionStatement (F := F)
  auxiliaryDimension : Realization.QuasiSplitAuxiliary.DerivedDimensionStatement (F := F)
  principal : Realization.PrincipalStatement (F := F)
  toralV : (R.auxiliary dimension auxiliaryDimension principal).ToralImages
  toralW : ((B.entry P.subset).auxiliary dimension auxiliaryDimension principal).ToralImages
  coverage : (J.withCoefficients original enlarged).Coverage
  tensor : (J.withCoefficients original enlarged).StableTensor
  inclusion : finiteHecke R.setup.targetCharacter (W \ V) ≤ Q.tests

namespace ProperProduct

variable (D : ProperProduct W)

abbrev source := D.I.withCoefficients D.C D.L
abbrev target := D.J.withCoefficients D.original D.enlarged
abbrev aux := (D.B.entry D.P.subset).auxiliary D.dimension D.auxiliaryDimension D.principal
abbrev quasi := (D.R.auxiliary D.dimension D.auxiliaryDimension D.principal).quasiSplit

end ProperProduct

namespace CoefficientCase.Enlargement

/-- Retain the enlarged source and auxiliary data as indices. This allows
the lifted rows to be used directly at a chosen proper position. -/
inductive ProperLift : {A : CoefficientCase.{0,0,0,0} F} → (Y : A.Enlargement W) →
    (E : AuxiliaryTransfer Y.D) → CoefficientFamilies.{0,0,0,0} E.basis → Type 1
  | level (D : ProperProduct W) : ProperLift D.source D.aux D.enlarged

namespace ProperLift

variable {Y : A.Enlargement W} {E : AuxiliaryTransfer Y.D}
    {L : CoefficientFamilies.{0,0,0,0} E.basis}

abbrev auxiliaryCase (E : AuxiliaryTransfer Y.D)
    (L : CoefficientFamilies.{0,0,0,0} E.basis) : CoefficientCase.{0,0,0,0} F :=
  ⟨E.H,E.center,E.character,W,E.tests,E.basis,L⟩

def originalTest (D : ProperLift Y E L) {p : E.character.Part W}
    (hp : E.character.IsUnipotentPart W p) (i : (auxiliaryCase E L).StableIndices p)
    (f : A.T.space) :
    ((auxiliaryCase E L).identityLabel rfl E.quasiSplit p hp i).OriginalTest A.V := by
  cases D with
  | level d =>
    exact d.target.originalTest d.coverage d.tensor d.quasi hp i
      ((d.R.linear_match d.localTransfer d.surj).choose f)

def HasRow (D : ProperLift Y E L) {p : E.character.Part W}
    (hp : E.character.IsUnipotentPart W p) (i : (auxiliaryCase E L).StableIndices p)
    (w : A.Z.unramifiedClasses A.V W →₀ ℂ) : Prop := by
  cases D with
  | level d =>
    exact RealizedTransfer.Level.AddedRow d.P d.J
      (d.target.present d.coverage d.tensor d.quasi hp i).added w

variable (D : ProperLift Y E L) (ho : Y.Coverage) (m : Y.Measures)
    (hi : LinearIndependent ℂ (heckeOrbital Y.P m.inclusion))
    {p : E.character.Part W} (hp : E.character.IsUnipotentPart W p)

def rows :
    LinearRows ho ((auxiliaryCase E L).identityLabel rfl E.quasiSplit p hp)
      (fun j => E.image ⟨⟨p,j.val⟩,j.property.2⟩) := by
  cases D with
  | level d =>
    exact d.realizes.properRows d.localTransfer d.surj d.rowsV d.rowsW m.inclusion d.inclusion
      hi d.dimension d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J ho d.coverage d.tensor hp

def pairs : (D.rows ho m hi hp).PairData := by
  cases D with
  | level d =>
    exact d.realizes.properPairData d.localTransfer d.surj d.rowsV d.rowsW d.dimension
      d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J ho d.coverage d.tensor hp
      m d.inclusion hi

theorem test (i : (auxiliaryCase E L).StableIndices p) (f : A.T.space) :
    ((D.rows ho m hi hp).family f).test i = D.originalTest hp i f := by
  cases D
  rfl

include hi in
theorem realizes {M : UnramifiedLeviSplitting.{0,0,0}} {N : Finset M.Place}
    {l : M.endoClasses N} (i : (auxiliaryCase E L).StableIndices p)
    (e : M.classes N ≃ A.Z.unramifiedClasses A.V W)
    (h : D.HasRow hp i ((M.transferVector l).embDomain e.toEmbedding)) :
    ((D.pairs ho m hi hp).pairs i).RealizesRow e l := by
  cases D with
  | level d =>
    exact d.realizes.proper_realizes d.localTransfer d.surj d.rowsV d.rowsW d.dimension
      d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J ho d.coverage d.tensor hp i
      m d.inclusion hi e h

theorem extra (i : (auxiliaryCase E L).StableIndices p)
    {w : A.Z.unramifiedClasses A.V W →₀ ℂ} (hw : w ≠ 0) (h : D.HasRow hp i w) :
    i ∈ ((D.rows ho m hi hp).family 0).extra := by
  cases D with
  | level d =>
    exact d.realizes.properRows_of_row d.localTransfer d.surj d.rowsV d.rowsW m.inclusion
      d.inclusion hi d.dimension d.auxiliaryDimension d.principal d.toralV d.toralW d.I d.J
      ho d.coverage d.tensor hp i hw h

end ProperLift
end CoefficientCase.Enlargement

namespace CoefficientCase.StableLevel.Sources.ProductData

variable {p : A.ζ.Part A.V} {R : StableLevel A p W} {L : R.Sources}
    {M : CoefficientSystem.{0,0,0,0} F} {X : M.Resolved}
    {j : WithTop R.L.Index} {e : (R.X.atLevi j).C.proper.reps.Index}
    (P : L.ProductData X ⟨j,some e⟩)
    (D : (R.X.atLevi j).ProperLift ((R.X.atLevi j).C.proper.aux e) ((L.lowerAt j).C e))
    (m : (R.X.atLevi j).Measures)
    (hi : LinearIndependent ℂ (heckeOrbital (R.X.atLevi j).P m.inclusion))

def properRows : P.Rows := D.rows P.rows m hi P.identity

def properPairs : (P.properRows D m hi).PairData := D.pairs P.rows m hi P.identity

theorem proper_test (f : (R.L.groupAt j).T.space) (i : P.block.Index) :
    ((P.properRows D m hi).family f).test i = D.originalTest P.identity i f :=
  D.test P.rows m hi P.identity i f

theorem proper_atTest (r : R.Restriction) (f : A.T.space) (i : P.block.Index) :
    (applyRows (P.properRows D m hi) r f).atTest i =
      (D.originalTest P.identity i (r.atLevi j f)).move (R.places_at j) := by
  change (((P.properRows D m hi).family ((r.terms f).testAt j)).test i).move (R.places_at j) = _
  rw [P.proper_test,r.testAt]

end CoefficientCase.StableLevel.Sources.ProductData
end Langlands.Stabilization.Geometric

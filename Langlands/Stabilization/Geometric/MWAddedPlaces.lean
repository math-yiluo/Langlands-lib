import Langlands.Stabilization.Geometric.MWOrdinaryHyperspecial
import Langlands.Endoscopy.Global.TransferSetup

/-! # The local inputs of (8.2) on the finite places added to V -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.Global Langlands.GroupScheme
open Langlands.Endoscopy.Global
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Geometric

open Langlands.Stabilization.Descent.GeometricCoefficients.Input

variable {F : Type} [Field F] [NumberField F] {V W : Finset (Langlands.Global.Place F)}
    {M : Setting F} {D : M.Datum} {R : Realization D}
    {Z : GlobalCentralTorus M.G} {ζ : Z.Character}

/-- Strongly regular auxiliary indices for the Levi datum, tested also
in the ambient quasi-split inner form. -/
def regularIn (G : Setting F) (T : TransferSetup R ζ) (v : FinitePlace F)
    (inc : (M.localStar (.inr v)).G ⟶ (G.localStar (.inr v)).G)
    (b : (T.target (.inr v)).Index) : Prop :=
  ∃ (e : R.AdmissibleTorus (.inr v)) (t : rationalPoints e.source.torus.toGrp),
    rationalPoints.map e.source.inclusion t = T.aux.localProjectionPoints (.inr v) b.2.val ∧
    M.StronglyRegularAt (.inr v) (e.point t) ∧
    G.StronglyRegularAt (.inr v) (rationalPoints.map inc (e.point t))

namespace UnramifiedLeviSplitting

variable (Y : UnramifiedLeviSplitting.{0,0,0})

/-- The splitting model has exactly the added places. -/
def addedSet (site : Y.Place ≃ (added V W)) : Finset Y.Place :=
  (added V W).attach.map site.symm.toEmbedding

/-- Local germ reduction and the symmetry at a ramified place.
The unramified weighted identity is kept separate. -/
structure PlaceRows (G : Setting F) (T : TransferSetup R ζ)
    (site : Y.Place ≃ (added V W)) (q : Y.Place) where
  inc : (M.localStar (.inr (site q).val)).G ⟶ (G.localStar (.inr (site q).val)).G
  closed : IsClosedSubgroup inc
  index : {b // regularIn G T (site q).val inc b} → Y.endoClasses {q}
  germ : ∀ L, (∀ b, Y.transferred L {q} (index b) = Y.endoscopic L {q} (index b)) →
    Y.Identity L {q}
  zero : ¬ M.IsUnramifiedAt D (site q).val → ∀ L l, Y.endoscopic L {q} l = 0
  twist : ¬ M.IsUnramifiedAt D (site q).val → Y.classes {q} ≃ Y.classes {q}
  invariant : ∀ h L k, Y.weighted L {q} (twist h k) = Y.weighted L {q} k
  factor : ∀ h b, ∃ c : ℂ, c ≠ 1 ∧ ∀ k,
    Y.transferFactor {q} (index b) (twist h k) = c * Y.transferFactor {q} (index b) k

end UnramifiedLeviSplitting

namespace UnramifiedLeviSystem

/-- Comparison between an arithmetic datum and one aggregate row of (8.2). -/
structure AddedModel (X : UnramifiedLeviSystem.{0,0,0}) (p : X.Pair) (m : X.Datum p)
    (G : Setting F) (T : TransferSetup R ζ) (V W : Finset (Langlands.Global.Place F)) where
  admissible : G.IsAdmissible V
  levi : M.IsAdmissible V
  elliptic : M.IsEllipticRelevant D
  outside : M.IsUnramifiedOutside D W
  Y : UnramifiedLeviSplitting.{0,0,0}
  site : Y.Place ≃ (added V W)
  rows : ∀ q, Y.PlaceRows G T site q
  ramified : X.DatumRamified p m ↔ ∃ q, ¬ M.IsUnramifiedAt D (site q).val
  top : Y.Levi
  toDatum : Y.endoClasses (Y.addedSet site) → X.datumClasses p m
  onto : Function.Surjective toDatum
  transferred : ∀ l, Y.transferred top (Y.addedSet site) l =
    X.transferred p (X.image p m (toDatum l))
  endoscopic : ∀ l, Y.endoscopic top (Y.addedSet site) l = X.endoscopicExpression p m (toDatum l)
  weightedSplits : Y.WeightedSplits
  endoscopicSplits : Y.EndoscopicSplits

namespace AddedModel

variable {X : UnramifiedLeviSystem.{0,0,0}} {p : X.Pair} {m : X.Datum p}
    {G : Setting F} {T : TransferSetup R ζ} (A : X.AddedModel p m G T V W)

/-- At the actual finite place `v`, for every model Levi and every
strongly regular generator, when the datum is unramified there. -/
def FundamentalAt (v : ↥(added V W)) : Prop :=
  M.IsUnramifiedAt D v.val →
    let q := A.site.symm v
    ∀ L b, A.Y.transferred L {q} ((A.rows q).index b) =
      A.Y.endoscopic L {q} ((A.rows q).index b)

end AddedModel
end UnramifiedLeviSystem

/-- Construct the local model with separate weighted inputs at the omitted
exceptions. Deduce (8.2) and vanishing for a datum new at the larger level. -/
def MWAddedPlacesStatement : Prop :=
  UnramifiedLeviTransferStatement.{0,0,0,0,0,0} →
  ∀ {F : Type} [Field F] [NumberField F] {M G : Setting F} {D : M.Datum}
    {R : Realization D} {Z : GlobalCentralTorus M.G} {ζ : Z.Character} {T : TransferSetup R ζ}
    {V W : Finset (Place F)} (Vfund : Finset (Place F)), V ⊂ W →
    ∀ {X : UnramifiedLeviSystem.{0,0,0}} {p : X.Pair} {m : X.Datum p}
      (A : X.AddedModel p m G T V W),
    (∀ v : ↥(added V W), Sum.inr v.val ∉ Vfund → A.FundamentalAt v) →
    (∀ v : ↥(added V W), Sum.inr v.val ∈ Vfund → A.FundamentalAt v) →
    (∃ B : X.LocalModel.{0,0,0,0,0,0} p m, B.model = A.Y ∧ ∀ q, q ∈ B.places) ∧
    (X.DatumRamified p m ↔ ¬ M.IsUnramifiedOutside D V) ∧
    (∀ l, X.transferred p (X.image p m l) = X.endoscopicExpression p m l) ∧
    (¬ M.IsUnramifiedOutside D V → ∀ l, X.transferred p (X.image p m l) = 0)

end Langlands.Stabilization.Geometric

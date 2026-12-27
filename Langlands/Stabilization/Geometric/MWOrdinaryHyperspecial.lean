import Langlands.Stabilization.Geometric.UntwistedLevelConjugacy
import Langlands.Stabilization.Geometric.HyperspecialUnit
import Langlands.Stabilization.Geometric.MWUnitTransfer
import Langlands.Stabilization.Geometric.OrdinaryHyperspecial

/-! # Ordinary hyperspecial independence for the MW geometric distributions -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology

universe u

namespace Langlands.Stabilization

open Descent.GeometricCoefficients Descent.StableCorrespondence Langlands.Stabilization.Geometric

namespace Descent.GeometricCoefficients

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Input

/-- Common integral levels away from a finite set. -/
def AgreeOutside (B C : Input F V) (W : Finset (Place F)) : Prop :=
  ∀ (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V),
    (Sum.inr v : Place F) ∉ W → HEq (B.levelSet v h) (C.levelSet v h)

abbrev localGroup (X : Triplet F) (v : FinitePlace F) :=
  (atCompletion X.space (.inr v)).group

variable (B : Input F V) (v : FinitePlace F)

local instance localAffine : IsAffineHom (localGroup B.X v).X.hom :=
  (atCompletion B.X.space (.inr v)).reductive.isAffineHom
local instance localSchemeAffine : IsAffine (localGroup B.X v).X.left :=
  isAffine_of_isAffineHom (localGroup B.X v).X.hom
local instance localTopology : TopologicalSpace (rationalPoints (localGroup B.X v)) :=
  rationalPointTopology (AtPlace F (.inr v)) (localGroup B.X v).X

/-- Trivial twisting data and hyperspecial spaces equal to the subgroups. -/
def Ordinary (B : Input F V) : Prop :=
  B.X.twist = Iso.refl _ ∧ B.X.dualTwist = 1 ∧ B.X.a = 1 ∧
  ∀ v h, B.levelSet v h = ((B.levels v h).val.K : Set _)

/-- Write the second subgroup in the first group's coordinates. -/
def levelIn (B : Input F V) (X : Triplet F) (e : B.X = X)
    (v : FinitePlace F) (h : (Sum.inr v : Place F) ∉ V) :
    Subgroup (rationalPoints (localGroup X v)) :=
  e ▸ (B.levels v h).val.K

/-- The added finite places. -/
def added (V W : Finset (Place F)) : Finset (FinitePlace F) :=
  (W \ V).preimage Sum.inr (Set.injOn_of_injective Sum.inr_injective)

omit [NumberField F] in
theorem outside {W : Finset (Place F)} (w : ↥(added V W)) : (Sum.inr w.val : Place F) ∉ V :=
  (Finset.mem_sdiff.mp (Finset.mem_preimage.mp w.property)).2

/-- Haar coordinates and an adjoint quotient at one added place. -/
structure UnitPlace {F : Type} [Field F] [NumberField F] (v : FinitePlace F)
    (G : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))) where
  adj : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))
  p : G ⟶ adj
  hp : IsAdjointQuotient p
  measurable : MeasurableSpace (rationalPoints G)
  borel : haveI := hp.isConnectedReductive.isAffineHom
          haveI := isAffine_of_isAffineHom G.X.hom
          @BorelSpace _ (rationalPointTopology (AtPlace F (.inr v)) G.X) measurable
  dg : @Measure _ measurable
  haar : haveI := hp.isConnectedReductive.isAffineHom
         haveI := isAffine_of_isAffineHom G.X.hom
         letI := rationalPointTopology (AtPlace F (.inr v)) G.X
         letI := measurable
         dg.IsHaarMeasure

/-- Two unit tests in one group, which can also be an auxiliary group. -/
structure Units {F : Type} [Field F] [NumberField F] (v : FinitePlace F) where
  G : GroupScheme (Spec (CommRingCat.of (AtPlace F (.inr v))))
  D : UnitPlace v G
  K : Subgroup (rationalPoints G)
  K' : Subgroup (rationalPoints G)
  m : rationalPoints D.adj

variable {B v}

namespace Units

variable (U : Units v)

def act := U.D.hp.innerAction.act U.m

def Carries : Prop := U.act '' (U.K : Set _) = (U.K' : Set _)

def OpenTarget : Prop :=
  haveI := U.D.hp.isConnectedReductive.isAffineHom
  haveI := isAffine_of_isAffineHom U.G.X.hom
  letI := rationalPointTopology (AtPlace F (.inr v)) U.G.X
  IsOpen (U.K' : Set (rationalPoints U.G))

def first := @normalizedUnit _ U.D.measurable U.D.dg U.K

def second := @normalizedUnit _ U.D.measurable U.D.dg U.K'

end Units

/-- Transport equations for the values in (8.1). Each pair has two
functions on arbitrary test tuples. Identifying them with weighted
orbital integrals is additional data in an application. -/
structure WeightedTransport {W : Finset (Place F)}
    (base : ∀ v : ↥(added V W), Units v.val)
    {X : UnramifiedLeviSystem.{0,0,0}} {I Λ : Type} (P : X.EllipticTable I Λ)
    {t : ∀ r, X.endo r → ℂ} (E : X.Expansion) (E' : (X.withTransferred t).Expansion) where
  Y : X.Pair → ∀ v : ↥(added V W), Units v.val
  ambient : ∀ j, Y (P.pair j) = base
  auxiliary : ∀ r, r ∉ Set.range P.pair → ∀ v, (Y r v).Carries ∧ (Y r v).OpenTarget
  τ : ∀ r, E'.classes r ≃ E.classes r
  factor : ∀ r l k, E'.factor r l k = E.factor r l (τ r k)
  J : ∀ r, E.classes r → (∀ v, rationalPoints (Y r v).G → ℂ) → ℂ
  J' : ∀ r, E'.classes r → (∀ v, rationalPoints (Y r v).G → ℂ) → ℂ
  first : ∀ r k, E.weighted r k = J r k (fun v => (Y r v).first)
  second : ∀ r k, E'.weighted r k = J' r k (fun v => (Y r v).second)
  change : ∀ r k f, J' r k f = J r (τ r k) (fun v x => f v ((Y r v).act x))

variable {W : Finset (Place F)} (B) (C : Input F V)

/-- At the ambient pairs use the specified levels. A correction on the
right stabilizing the source subgroup allows the choice of good position. -/
def ambientUnits (e : B.X = C.X) (D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup B.X v.val))
    (m c : ∀ v, rationalPoints (D v).adj) (v : ↥(added V W)) : Units v.val :=
  ⟨_, D v, (B.levels v.val (outside v)).val.K, C.levelIn B.X e.symm v.val (outside v), m v * c v⟩

end Input

open Input

/-- An ordinary problem at the original set of places. The comparison
rows cover the exceptional places in `extra` through the local models. -/
structure PermittedSetting (x : GeometricSetting F) where
  A : OrdinaryFamily F
  inputs : A.Inputs
  member : x ∈ A.settings
  U : A.Solution
  D : U.Levels
  R : D.StableLevels
  Q : Set ↥A.settings
  included : (⟨x, member⟩ : ↥A.settings) ∈ Q
  localInputs : ∀ i ∈ Q, R.LocalInputs i
  closed : ∀ i ∈ Q, ∀ e, let n := (A.system U.a).next i e
    n ∈ Q ∧ D.Products n ∧ D.GlobalOne n
  ram : R.Vram ⟨x, member⟩ ⊆ x.V
  products : D.Products ⟨x, member⟩
  global : D.GlobalOne ⟨x, member⟩
  factors : OrdinaryFamily.Solution.Levels.StableLevels.StableFactors (D := D) ⟨x, member⟩

namespace PermittedSetting

variable {x : GeometricSetting F} (A : PermittedSetting x)

abbrev i : ↥A.A.settings := ⟨x, A.member⟩

def Fits (q : x.G.toMultipleGroup.IsQuasiSplit) (p : x.ζ.Part x.V) {I Λ : Type}
    (d : I → x.D.delta p) {W : Finset (Place F)} (h : x.V ⊆ W)
    {X : UnramifiedLeviSystem.{0,0,0}} (P : X.EllipticTable I Λ) (t : ∀ r, X.endo r → ℂ) : Prop :=
  Nonempty (P.Realization t (A.D.X A.i W h) (A.D.W A.i) q (A.R.quasi A.i q)
    (A.R.sM A.i W h) fun a => ⟨p, d a⟩)

end PermittedSetting

namespace System

attribute [local instance] localAffine localSchemeAffine localTopology

variable (S : System.{u} F V)

/-- Ordinary coordinates at `V` for both systems. Enlarged coefficients
appear in `rows` through all the terms of (10.11), including proper Levis. -/
structure OrdinaryPair (i j : S.Inner) (e : (S.input i.val).X = (S.input j.val).X) where
  G : GlobalKGroup F
  group : G = (S.input i.val).X.base.G
  q : G.toMultipleGroup.IsQuasiSplit
  Z : GlobalCentralTorus G
  ζ : Z.Character
  T : GeometricTests ζ V
  D₁ : DistributionBasis ζ V T
  D₂ : DistributionBasis ζ V T
  A : PermittedSetting (F := F) ⟨G,Z,ζ,V,T,D₁⟩
  B : PermittedSetting (F := F) ⟨G,Z,ζ,V,T,D₂⟩
  /-- Simultaneous evaluation and matching on a common test that can depend
  on the MW class. A geometric part need not isolate that class. -/
  original : ∀ (O : (S.input i.val).Class) (R : (S.input j.val).Class), HEq O R →
    ∃ parts : Finset (ζ.Part V), ∀ (f : (S.input i.val).ordinary.Q)
      (g : (S.input j.val).ordinary.Q), HEq f g → ∃ t : T.space,
      Nonempty (S.RestrictionFromUnits i O (A.U.problem A.i) parts f t) ∧
      Nonempty (S.RestrictionFromUnits j R (B.U.problem B.i) parts g t)
  basis : ∀ p : ζ.Part V, {d : D₁.delta p // (⟨p,d⟩ : D₁.ΔE) ∈ D₁.Δ} ≃
    {d : D₂.delta p // (⟨p,d⟩ : D₂.ΔE) ∈ D₂.Δ}
  stable : ∀ p d, (D₂.B p (basis p d).val).val = (D₁.B p d.val).val
  rows : ∀ (p : ζ.Part V) (W₀ : Finset (Place F)), ∃ W, W₀ ⊆ W ∧ ∃ h : V ⊆ W,
    (S.input i.val).AgreeOutside (S.input j.val) W →
    ∃ D : ∀ v : ↥(added V W), UnitPlace v.val (localGroup (S.input i.val).X v.val),
    ∀ m : ∀ v, rationalPoints (D v).adj,
    (∀ v, (D v).hp.innerAction.act (m v) '' ((S.input i.val).levels v.val (outside v)).val.K =
      ((S.input j.val).levelIn (S.input i.val).X e.symm v.val (outside v) : Set _)) →
    ∃ c : ∀ v, rationalPoints (D v).adj,
    (∀ v, (D v).hp.innerAction.act (c v) '' ((S.input i.val).levels v.val (outside v)).val.K =
      (((S.input i.val).levels v.val (outside v)).val.K : Set _)) ∧
    ∃ (X : UnramifiedLeviSystem.{0,0,0}) (t : ∀ r, X.endo r → ℂ)
      (E : X.Expansion) (E' : (X.withTransferred t).Expansion)
      (Λ : Type) (_ : Fintype Λ)
      (P : X.EllipticTable {d : D₁.delta p // (⟨p,d⟩ : D₁.ΔE) ∈ D₁.Δ} Λ),
      Nonempty (WeightedTransport (ambientUnits (S.input i.val) (S.input j.val) e D m c) P E E') ∧
      A.Fits q p Subtype.val h P X.transferred ∧ B.Fits q p (fun d => (basis p d).val) h P t

structure OrdinaryUnitInputs : Prop where
  ordinary : ∀ i : S.Inner, (S.input i.val).Ordinary
  integral : ∀ i j : S.Inner, (S.input i.val).RelatedLevels (S.input j.val) →
    ∃ E, (S.input i.val).AgreeOutside (S.input j.val) E
  pairs : ∀ (i j : S.Inner) (h : (S.input i.val).RelatedLevels (S.input j.val)),
    Nonempty (S.OrdinaryPair i j h.1)

end System
end Descent.GeometricCoefficients

/-- Conditional reduction of untwisted MW VI.5.2(1) via (10.11) with
the original-level localization and the local comparison models. -/
def MWOrdinaryHyperspecialStatement : Prop :=
  UntwistedLevelConjugacyStatement → HyperspecialUnitStatement.{0,0} →
  HarmonicAnalysis.AdjointInnerHaarStatement.{0} → MWUnitTransferStatement.{u} →
  OrdinaryRestrictionStatement.{u} → OrdinaryRecursionStatement →
  HyperspecialIndependenceStatement.{0,0,0,0,0,0,0,0} → OrdinaryHyperspecialStatement →
  ∀ {F : Type} [Field F] [NumberField F] {V : Finset (Place F)} (S : System.{u} F V),
    S.OrdinaryUnitInputs → S.HyperspecialStatement

end Langlands.Stabilization

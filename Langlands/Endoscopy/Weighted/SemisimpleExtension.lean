import Langlands.Endoscopy.Weighted.GeometricExtension
import Langlands.Endoscopy.Weighted.ShiftTransport

/-! # Geometric extension using semisimple class maps and Lie weights -/

noncomputable section
open Filter Topology CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r s l

/-- The ambient regular rows are a restriction of the Levi matching rows.
The larger family is used for central translations. -/
def RestrictsRows {A B : Tests.{u,v}} (ambient levi : Matching A B) : Prop :=
  ∀ j : ambient.regular, ∃ hj : j.val ∈ levi.regular, ambient.coeff j = levi.coeff ⟨j.val, hj⟩

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {P : RegularData.{u,v,w,t} F}

/-- Invariants for the two regular parameter spaces, the morphism comparing
them and the geometric centralizers on the twisted side. -/
structure ClassData (P : RegularData.{u,v,w,t} F) where
  C : Type s
  Y : Type s
  [topC : TopologicalSpace C]
  [topY : TopologicalSpace Y]
  [topIndex : TopologicalSpace P.B.Index]
  p : P.A.Index → Y
  q : P.B.Index → C
  d : C → Y
  q_cont : Continuous q
  d_cont : Continuous d
  eval_cont : ∀ f : P.B.Q, Continuous fun j => P.B.eval j f
  dense : Dense P.h.regular
  levi : Matching P.A P.B
  restricts : RestrictsRows P.h levi
  transfer : levi.IsTransfer P.T
  matched : MatchedInvariants levi p q d
  K : Type l
  [field : Field K]
  [charZero : CharZero K]
  emb : F →+* K
  G : GroupScheme (Spec (CommRingCat.of K))
  [affine : IsAffineHom G.X.hom]
  [finite : LocallyOfFiniteType G.X.hom]
  M : SubgroupFunctor G
  closed : M.IsClosedRepresentable
  y : C → (G ≅ G)

attribute [instance] ClassData.topC ClassData.topY ClassData.field
  ClassData.charZero ClassData.affine ClassData.finite

namespace ClassData
variable (H : ClassData.{u,v,w,t,s,l} P)

abbrev ordinaryFilter (c : H.C) := classFilter H.p (H.d c)

abbrev stableFilter (c : H.C) := classFilter H.q c

abbrev equi (c : H.C) := Equisingular H.M (H.y c)

/-- Ordinary local expansion inputs on the support classes. -/
def LocalExpansions : Prop :=
  (∀ c, FiniteDimensional ℂ (LocalTests P.A (H.ordinaryFilter c))) ∧
  ∀ c, H.equi c → FiniteDimensional ℂ (LocalTests P.B (H.stableFilter c)) ∧
    ∃ V : LocalComparison P.A P.E,
      V.Expands P.R (H.ordinaryFilter c) (H.stableFilter c) P.h.regular ∧
      V.Vanishes (H.ordinaryFilter c)

end ClassData

/-- Central translations at the level of tests and semisimple classes,
with the weight spaces for the adjoint action and ordinary descent data. -/
structure ClassShifts (H : ClassData.{u,v,w,t,s,l} P) where
  I : Type
  J : Type
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  S : Finset (I → ℤ)
  S' : Finset (J → ℤ)
  D : J → I → ℤ
  roots : TwistRoots F S S' D
  small : SmallRootCoordinates S
  a : Torus F I → OrbitalTranslation P.A
  b : Torus F J → OrbitalTranslation P.B
  σ : Torus F J → H.C → H.C
  χ : Torus F I →* ℂˣ
  locally_constant : IsLocallyConstant χ
  rows : ∀ᶠ x in 𝓝 1, TranslatedRows H.levi (a x) (b (torusMap D x)) (χ x)
  continuous : ∀ x, Continuous (σ x)
  classes : ∀ x j, H.q ((b x).index j) = σ x (H.q j)
  z : Torus F I → (H.G ≅ H.G)
  weights : ShiftWeights H.emb H.M H.y z S
  representatives : ShiftRepresentatives H.M H.y z (fun x => σ (torusMap D x))
  W : WeightedDescent P.A S
  ordinary : W.Realizes P.R (fun x => (a x).onDist) coordinateRadius
  covers : geometric P.A H.ordinaryFilter ≤ W.space
  auxiliary : ∀ δ ∈ geometric P.B H.stableFilter, ∀ n,
    (P.E.data n).ShiftData S' coordinateRadius (fun x => (b x).onDist) δ

attribute [instance] ClassShifts.finiteI ClassShifts.finiteJ

/-- Only the Levi rows must be preserved under the translations.
Detection and support control refer to the ambient regular locus. -/
def ClassTransportStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (P : RegularData.{u,v,w,t} F)
    (H : ClassData.{u,v,w,t,s,l} P) (U : ClassShifts H),
    (∀ c, RowsNear P.h (H.ordinaryFilter c) (H.stableFilter c) ∧
      Detects P.B (H.stableFilter c) P.h.regular) ∧
    GeometricShifts U.S U.D P.T H.stableFilter H.equi
      (fun x => (U.a x).onDist) (fun x => (U.b x).onDist)

/-- The regular identity for the specified family implies equality on the
sum of the local duals for the semisimple class map. -/
def SemisimpleIdentityStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ι : Type r) (p : ι → RegularData.{u,v,w,t} F),
    RegularData.OnRegular p → ∀ i (H : ClassData.{u,v,w,t,s,l} (p i)),
    H.LocalExpansions → ∀ (_ : ClassShifts H), ∀ δ ∈ geometric (p i).B H.stableFilter,
      (p i).E.rE (p i).root (p i).D.coefficient δ = (p i).R.r ((p i).T.dualMap δ)

def SemisimpleExtensionStatement : Prop :=
  ClassTransportStatement.{u,v,w,t,s,l} ∧ SemisimpleIdentityStatement.{u,v,w,t,r,s,l}

end Langlands.Endoscopy.Weighted.Unramified

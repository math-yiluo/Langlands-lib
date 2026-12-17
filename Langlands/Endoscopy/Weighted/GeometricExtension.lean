import Langlands.Endoscopy.Weighted.RegularComparison
import Langlands.Endoscopy.Weighted.WeightedShift
import Langlands.Endoscopy.Weighted.LogGermRigidity
import Langlands.Endoscopy.Weighted.LogGerm.TwistPullback

/-! # Passage from the regular sums to the geometric orbital dual -/

noncomputable section
open Filter Topology Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Endoscopy.Weighted.Unramified

universe u v w t r s

variable {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

/-- Filters on orbital indices attached to corresponding supports.
Only equisingular supports require ordinary germ expansions. -/
structure GermSupports (P : RegularData.{u,v,w,t} F) where
  C : Type s
  source : C → Filter P.A.Index
  stable : C → Filter P.B.Index
  equi : C → Prop
  source_finite : ∀ c, FiniteDimensional ℂ (LocalTests P.A (source c))
  stable_finite : ∀ c, equi c → FiniteDimensional ℂ (LocalTests P.B (stable c))
  nearby : ∀ c, RowsNear P.h (source c) (stable c)
  detects : ∀ c, Detects P.B (stable c) P.h.regular
  local_germs : ∀ c, equi c → ∃ H : LocalComparison P.A P.E,
    H.Expands P.R (source c) (stable c) P.h.regular ∧ H.Vanishes (source c)

variable {P : RegularData.{u,v,w,t} F}

/-- The sum of the local duals on the equisingular locus. -/
abbrev GermSupports.equisingular (L : GermSupports P) :=
  geometric P.B (fun c : {c // L.equi c} => L.stable c.val)

/-- Equisingular extension and support of the transfer on all classes. -/
def EquisingularExtensionStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ι : Type r) (p : ι → RegularData.{u,v,w,t} F),
    RegularData.OnRegular p → ∀ i (L : GermSupports.{u,v,w,t,s} (p i)),
    (geometric (p i).B L.stable).map (p i).T.dualMap ≤ geometric (p i).A L.source ∧
    ∀ δ ∈ L.equisingular, (p i).endoscopic δ = (p i).transferred δ

/-- Central translations, the ordinary descent diagram, and the auxiliary
lift data for all nodes. The general position requirement is pointwise
in the stable distribution. -/
structure Deformations (L : GermSupports.{u,v,w,t,s} P) where
  I : Type
  J : Type
  [finiteI : Fintype I]
  [finiteJ : Fintype J]
  S : Finset (I → ℤ)
  S' : Finset (J → ℤ)
  D : J → I → ℤ
  roots : TwistRoots F S S' D
  small : SmallRootCoordinates S
  shift : Torus F I → Module.End ℂ (Dist P.A)
  shift' : Torus F J → Module.End ℂ (Dist P.B)
  W : WeightedDescent P.A S
  ordinary : W.Realizes P.R shift coordinateRadius
  covers : geometric P.A L.source ≤ W.space
  auxiliary : ∀ δ ∈ geometric P.B L.stable, ∀ n, (P.E.data n).ShiftData S' coordinateRadius shift' δ
  generic : ∀ δ ∈ geometric P.B L.stable, ∀ᶠ a in 𝓝 (1 : Torus F I),
    (∀ α ∈ S, eval α a ≠ 1) → shift' (torusMap D a) δ ∈ L.equisingular ∧
      P.T.dualMap (shift' (torusMap D a) δ) = shift a (P.T.dualMap δ)

attribute [instance] Deformations.finiteI Deformations.finiteJ

namespace Deformations
variable {L : GermSupports.{u,v,w,t,s} P} (U : Deformations L)

def left (δ : Dist P.B) (a : Torus F U.I) : ℂ :=
  P.endoscopic (U.shift' (torusMap U.D a) δ)

def right (δ : Dist P.B) (a : Torus F U.I) : ℂ :=
  P.R.r (U.shift a (P.T.dualMap δ))

/-- Both unshifted values are constant terms in the same source coordinates. -/
def Expansions (δ : Dist P.B) : Prop :=
  Expansion U.S coordinateRadius (U.left δ) (P.endoscopic δ) ∧
  Expansion U.S coordinateRadius (U.right δ) (P.transferred δ)

end Deformations

/-- The deformation expansions do not require the regular identity. -/
def GeometricExpansionsStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (P : RegularData.{u,v,w,t} F)
    (L : GermSupports.{u,v,w,t,s} P) (U : Deformations L),
    ∀ δ ∈ geometric P.B L.stable, U.Expansions δ

/-- Comparison in general position and equality at the original distribution. -/
def WeightedIdentityStatement : Prop :=
  ∀ (F : Type t) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (ι : Type r) (p : ι → RegularData.{u,v,w,t} F),
    RegularData.OnRegular p → ∀ i (L : GermSupports.{u,v,w,t,s} (p i)) (U : Deformations L),
    ∀ δ ∈ geometric (p i).B L.stable,
      GenericEq U.S (U.left δ) (U.right δ) ∧ (p i).endoscopic δ = (p i).transferred δ

def GeometricExtensionStatement : Prop :=
  EquisingularExtensionStatement.{u,v,w,t,r,s} ∧ GeometricExpansionsStatement.{u,v,w,t,s} ∧
    WeightedIdentityStatement.{u,v,w,t,r,s}

end Langlands.Endoscopy.Weighted.Unramified

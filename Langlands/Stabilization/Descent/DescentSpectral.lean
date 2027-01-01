import Langlands.Stabilization.Descent.DescentResidual
import Langlands.Stabilization.Spectral.Theorem.Closing

/-! # From the finite geometric residual to the spectral application -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
open AlgebraicGeometry CategoryTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Descent

open Langlands.Global GroupScheme GeometricCoefficients Spectral Spectral.Theorem AdelicTwist.Stability

universe v w v' w' u r t z

namespace DescentSpectral

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {D : AdelicTwist F G} {K : AdelicLevels F G} {V : Finset (FinitePlace F)}

/-- One level of the geometric side before the reduction of VII.3.5. -/
structure LevelData (D : AdelicTwist F G) (K : AdelicLevels F G) (V : Finset (FinitePlace F)) where
  C : System.{r} F (places V)
  j : C.I
  P : C.Parameters
  group : (C.input j).G = G
  twist : HEq (C.input j).X.twist D.theta.asIso
  levels : ∀ p ∉ V, HEq ((C.input j).levelGroup (.inr p)) (K.L p).toSubgroup
  origin : ∀ p ∉ V, (C.input j).origin (.inr p) ∈ (C.input j).levelGroup (.inr p)
  tests : D.Test → (C.input j).ordinary.Q
  rows : OrbitalCoefficients C j

def LevelData.side (B : LevelData.{r} D K V) (h : DescentResidual.Reduced B.P B.j) :
    GeometricSide.{r} D K V where
  C := B.C
  j := B.j
  group := B.group
  twist := B.twist
  levels := B.levels
  origin := B.origin
  tests := B.tests
  rows := B.rows
  exceptional := DescentResidual.classes B.P B.j
  reduced := h

/-- A fixed triplet with its adelic spectral data and the unreduced
geometric data at all admissible levels. -/
structure Host (F : Type) [Field F] [NumberField F] where
  X : Triplet F
  G : GroupScheme (Spec (CommRingCat.of F))
  [affine : IsAffine G.X.left]
  [localFinite : LocallyOfFiniteType G.X.hom]
  [affineHom : IsAffineHom G.X.hom]
  D : AdelicTwist F G
  K : AdelicLevels F G
  ram : Finset (FinitePlace F)
  I : Type w
  S : AdelicSpectrum.{v,w} D K ram I
  N : AdelicSpectralNorms D
  P : AdelicDiscreteModel D
  d : I → ℂ
  E : AdelicEndoscopicFamily.{v,w,v',w',u} S
  level : ∀ V, ram ⊆ V → LevelData.{r} D K V
  host : ∀ V hr, let B := level V hr
    (B.C.input B.j).X = X

attribute [instance] Host.affine Host.localFinite Host.affineHom

namespace Host

variable (C : Host.{v,w,v',w',u,r} F)

def Reduced : Prop :=
  ∀ V hr, let B := C.level V hr
    DescentResidual.Reduced B.P B.j

def FiniteResidual : Prop :=
  ∀ V hr, let B := C.level V hr
    (DescentResidual.classes B.P B.j).Finite

def situation (h : C.Reduced) : Situation.{v,w,v',w',u,r} F where
  G := C.G
  D := C.D
  K := C.K
  ram := C.ram
  I := C.I
  S := C.S
  N := C.N
  P := C.P
  d := C.d
  E := C.E
  geometry := fun V hr => (C.level V hr).side (h V hr)

/-- The spectral hypotheses apply to the precise residual of VII.3.5. -/
structure Premises : Prop where
  descent : ∀ V hr, let B := C.level V hr
    DescentResidual.Reduction B.P B.j
  spectral : ∀ h : C.Reduced, C.FiniteResidual →
    Situation.Inputs.{v,w,v',w',u,r,t,z} (C.situation h)

/-- In particular, equality on the exceptional classes and equality
of every orbital coefficient there are conclusions of the spectral step. -/
def Solved : Prop :=
  C.FiniteResidual ∧ ∃ h : C.Reduced, (C.situation h).GlobalIdentities ∧
    ∀ V hr, let B := C.level V hr
      ∀ x, B.P.AE B.j x = (B.P.data B.j).invariant x

end Host
end DescentSpectral

open DescentSpectral

def DescentSpectralStatement : Prop :=
  DescentResidualStatement.{r} →
  ∀ {F : Type} [Field F] [NumberField F] (C : Host.{v,w,v',w',u,r} F),
    Host.Premises.{v,w,v',w',u,r,t,z} C → C.Solved

end Langlands.Stabilization.Descent

import Langlands.Stabilization.Descent.DescentSpectral
import Langlands.Stabilization.Descent.DescentRankSubstitution
import Langlands.Stabilization.Descent.NonstandardFactorization

/-! # Simultaneous induction for global triplets and nonstandard triples -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500

namespace Langlands.Stabilization.Descent

open GeometricCoefficients DescentSpectral Nonstandard

universe v w v' w' u r t z
universe i j k l m o x y b e h a1 a2 a3 a4 a5 a6 a7 b1 b2 b3 b4 b5 b6 b7 d

namespace DescentSimultaneous

variable {F K : Type} [Field F] [NumberField F] [Field K] [NumberField K]

/-- The global triplet part of VI.1.1. Only a quasi-split inner triplet
can be used at equal dimension, and only by a host of the other kind. -/
def Earlier (Y : Triplet K) (X : Triplet F) : Prop :=
  (Y.dimSC < X.dimSC ∧ (X.QuasiSplitInner → Y.QuasiSplitInner)) ∨
  (Y.dimSC = X.dimSC ∧ Y.QuasiSplitInner ∧ ¬ X.QuasiSplitInner)

/-- Hosts available to prove VI.5.6 at cost `n` according to VI.5.8. -/
def BeforeCost (Y : Triplet K) (n : ℕ) : Prop :=
  Y.dimSC < n ∨ (Y.dimSC = n ∧ (Y.QuasiSplitInner ∨ Y.Particular))

/-- A collection fixed across all number fields before the induction. -/
structure Hosts where
  family : ∀ (F : Type) [Field F] [NumberField F], Set (Host.{v,w,v',w',u,r} F)

namespace Hosts

variable (H : Hosts.{v,w,v',w',u,r})

def Prior (X : Triplet F) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (B : Host.{v,w,v',w',u,r} K),
    B ∈ H.family K → Earlier B.X X → B.Solved

def Ready (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (B : Host.{v,w,v',w',u,r} K),
    B ∈ H.family K → BeforeCost B.X n → B.Solved

def Below (n : ℕ) : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (B : Host.{v,w,v',w',u,r} K),
    B ∈ H.family K → B.X.dimSC < n → B.Solved

def All : Prop :=
  ∀ {K : Type} [Field K] [NumberField K] (B : Host.{v,w,v',w',u,r} K),
    B ∈ H.family K → B.Solved

end Hosts

/-- The two constructions required by the induction. The first supplies
inputs before spectral closure. The second supplies a decomposition at
the new cost before applying the nonstandard comparison theorem. -/
structure Steps (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{d}) : Prop where
  host : ∀ {F : Type} [Field F] [NumberField F] (C : Host.{v,w,v',w',u,r} F),
    C ∈ H.family F → M.Below (DescentRank.limit C.X) → H.Prior C.X →
    Host.Premises.{v,w,v',w',u,r,t,z} C
  cost : ∀ n, M.Below n → H.Ready n →
    Presentations.Factored.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d} M n

end DescentSimultaneous

open DescentSimultaneous

/-- Global induction at the exclusive dimension and cost thresholds of VI.5.8. -/
def DescentSimultaneousStatement : Prop :=
  DescentResidualStatement.{r} → DescentSpectralStatement.{v,w,v',w',u,r,t,z} →
  NonstandardFactorizationStatement.{i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d} →
  ∀ (H : Hosts.{v,w,v',w',u,r}) (M : Presentations.{d}),
    Steps.{v,w,v',w',u,r,t,z,i,j,k,l,m,o,x,y,b,e,h,a1,a2,a3,a4,a5,a6,a7,b1,b2,b3,b4,b5,b6,b7,d} H M →
    H.All ∧ ∀ n, M.Below n

end Langlands.Stabilization.Descent

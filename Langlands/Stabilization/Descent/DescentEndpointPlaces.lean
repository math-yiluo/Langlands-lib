import Langlands.Stabilization.Descent.DescentSimultaneous
import Langlands.Stabilization.Descent.SplittingExtension
import Langlands.Stabilization.Descent.ParameterPlaces

/-! # Applying VII.2.5 at the levels of a fixed host -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 3400000
set_option maxRecDepth 3500
namespace Langlands.Stabilization.Descent

open Langlands.Global GeometricCoefficients StableParameters DescentSpectral DescentSimultaneous
open Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct Classical

universe v w v' w' u r

namespace DescentEndpoint

variable {F : Type} [Field F] [NumberField F] (H : Hosts.{v,w,v',w',u,r})
  (C : Host.{v,w,v',w',u,r} F)

/-- The outside-place data used in checking the support condition at each level. -/
abbrev Levels := ∀ V hr, (C.level V hr).P.Places

abbrev Source (V : Finset (FinitePlace F)) (hr : C.ram ⊆ V) :=
  let B := C.level V hr
  (B.P.data B.j).source

abbrev Distributions (V : Finset (FinitePlace F)) (hr : C.ram ⊆ V) :=
  let B := C.level V hr
  Dist (B.C.input B.j).ordinary

/-- A common decomposition of the two distributions at the larger level.
The tensor factors refer to the omitted places and the retained places. -/
def Tensors (W : Finset (FinitePlace F)) (hw : C.ram ⊆ W) (x : Stab (Source C W hw))
    {U B : ModuleCat.{0} ℂ} (D E : U ⊗[ℂ] B) : Prop :=
  let A := C.level W hw
  ∃ t : Distributions C W hw →ₗ[ℂ] (U ⊗[ℂ] B),
    D = t ((A.P.data A.j).invariant x) ∧ E = t (A.P.AE A.j x)

/-- Ordinary and endoscopic splitting formulas with a common top term
construction and smaller hosts at the proper terms. -/
def Splitting (V : Finset (FinitePlace F)) (hr : C.ram ⊆ V) (x : Stab (Source C V hr))
    (W : Finset (FinitePlace F)) (hw : C.ram ⊆ W) (y : Stab (Source C W hw)) : Prop :=
  let A := C.level V hr
  ∃ (J : Type) (_ : Fintype J) (top : J) (weight : J → ℂ)
    (U B : J → ModuleCat.{0} ℂ) (a : ∀ i, U i →ₗ[ℂ] ℂ)
    (I : ∀ i, B i →ₗ[ℂ] Distributions C V hr) (D E : ∀ i, U i ⊗[ℂ] B i),
    weight top = 1 ∧ Tensors C W hw y (D top) (E top) ∧
    (∀ i, i ≠ top → ∃ L : Host.{v,w,v',w',u,r} F,
      L ∈ H.family F ∧ L.X.dimSC < C.X.dimSC ∧
      ∃ (hl : L.ram ⊆ W) (z : Stab (Source L W hl)), Tensors L W hl z (D i) (E i)) ∧
    (A.P.data A.j).invariant x = ∑ i, weight i • splittingContract (a i) (I i) (D i) ∧
    A.P.AE A.j x = ∑ i, weight i • splittingContract (a i) (I i) (E i)

/-- Extend the set of places until the parameter is good, in the same
global coordinates. Only the nonexceptional parameters need this step. -/
def Enlargement (R : Levels C) : Prop :=
  ∀ V hr, let A := C.level V hr
    ∀ x ∉ (A.P.data A.j).exceptional, ¬ (R V hr A.j).Good x →
    ∃ (W : Finset (FinitePlace F)) (h : V ⊆ W),
      let hw := Finset.Subset.trans hr h
      let B := C.level W hw
      ∃ e : Source C V hr = Source C W hw,
        let y := cast (congrArg Stab e) x
        (R W hw B.j).Good y ∧ Splitting H C V hr x W hw y

/-- Good-parameter output required from the comparison at each level. -/
def GoodComparison (R : Levels C) : Prop :=
  ∀ V hr, let B := C.level V hr
    ∀ x, (R V hr B.j).Good x → x ∉ (B.P.data B.j).exceptional →
      B.P.AE B.j x = (B.P.data B.j).invariant x

/-- Remaining localization data for passing to local classes. -/
def Localization : Prop :=
  ∀ V hr, let B := C.level V hr
    (B.P.data B.j).CentreCompatibility ∧ (∀ i, (B.P.data i).RationalLocalization) ∧
      B.P.EndoscopicLocalization

end DescentEndpoint

open DescentEndpoint

/-- Removal of the good-place condition in the geometric input to the
host step, retaining the finite exceptional residual. -/
def DescentEndpointPlacesStatement : Prop :=
  SplittingDiscrepancy.{0,0} → DescentResidualStatement.{r} →
  ∀ {F : Type} [Field F] [NumberField F] (H : Hosts.{v,w,v',w',u,r})
    (C : Host.{v,w,v',w',u,r} F) (R : Levels C),
    H.Prior C.X → Localization C → (¬ C.X.QuasiSplitInner → Enlargement H C R) →
    (¬ C.X.QuasiSplitInner → GoodComparison C R) →
    (∀ V hr, let B := C.level V hr
      DescentResidual.Reduction B.P B.j) ∧ C.FiniteResidual ∧ C.Reduced

end Langlands.Stabilization.Descent

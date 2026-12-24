import Langlands.Endoscopy.Weighted.DiagramPinnedReduction
import Langlands.Endoscopy.Weighted.LeviFullReduction

/-! # A realization of the covering Levi comparison from pinning transports -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj ValuativeRel Classical
namespace Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning
open GroupScheme GroupScheme.GaloisPointComparison Nonstandard Principal RootCharacter RootOrbitUnits
open TwistedConjugacy LocalDuality StableOrbit WeylCup DiagramTransferRoots

set_option maxRecDepth 4096
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {R : MatchedRoots F} [Normal F R.K] [Algebra R.K (SeparableClosure F)]
  [IsScalarTower F R.K (SeparableClosure F)] {E : MatchedPinning R}
  [TopologicalSpace E.U'] [IsTopologicalGroup E.U'] [IsTopologicalGroup E.W]

variable {p : E.W →* Gal(SeparableClosure F/F)} {hp : DenseRange p}
  {reg : ∀ f : Gal(SeparableClosure F/F) → E.U, IsLocallyConstant f → E.C.regular f}
  {b : R.R.CorootSystem hp reg E.Q R.q.s E.Z.representative}
  {r : NormRoots E.C R.R} {u : R.q.DualNormRoots p E.D E.Z.representative}
  {d : R.q.WeilLift p (R.q.gauges b)}
  {Λ : Type} [Group Λ] {a : DiagramRootSymmetry R.C Λ}
  {M N M' N' : Type} [CommGroup M] [CommGroup N] [CommGroup M'] [CommGroup N']
  {Z : TorusComplex Λ M N} {Z' : TorusComplex Λ M' N'}
  {δ : Λ →* MulAut (SeparableClosure F)ˣ} {c : a.orientation.Evaluation δ Z}
  {c' : a.orientation.Evaluation (1 : Λ →* MulAut ℂˣ) Z'}
  {L : SignedAction E.W a.orientation.signs}
  {Dg : R.q.Placement b R.R.powers r u (L := L) (c := c) (c' := c')}
  {J₀ : SignedModel.{0,0,0,0,0,0,0,0} L c.coordinates c'.coordinates}
  {J₁ J₂ Y₁ : Type*} [Group J₁] [Group J₂] [MulDistribMulAction Λ J₁]
  {B₁ : TwistedSpace J₂ Y₁} {π₁ : J₁ →* J₂} {T₁ : TwistedCoordinates Z B₁ π₁}
  {A₁ : Normalizers T₁} {J₃ J₄ : Type*} [Group J₃] [Group J₄] [MulDistribMulAction Λ J₃]
  {π₂ : J₃ →* J₄}
  (P₀ : Dg.PinnedData J₀ R.m.ε d E.t E.p E.χ E.i A₁ π₂)
  {B₂ : Dg.Logarithms J₀} {hY : ∀ f, E.D.regular f ↔ Continuous f}
  (E₀ : Dg.Pairings J₀ d B₂ hY) (hc : Continuous p) (hs : R.q.AllSigns R.m.ε)
  (hl : IsLocallyConstant E.t.v)

/-- Assemble the two enlargements using the powers of the restricted roots.
The common model on the last enlargement is specialized by the logarithm map. -/
def pinnedReduction : E.FullReduction J₀.model where
  p := p
  dense := hp
  continuous := hc
  regular := reg
  dualRegular := hY
  b := b
  n := R.R.powers
  odd := fun j _ => R.R.powers_odd j
  r := r
  u := u
  d := d
  signs := hs
  lc := hl
  values := P₀.values
  inner := E₀.inner
  T := B₂.specialization
  middle := E₀.middle
  forget := E₀.forget
  extend := E₀.extend

/-- Both cycle comparisons use the same orbit embedding and the same
geometric and dual pinning transports. -/
def pinnedRealization : E.Realization where
  model := J₀.model
  reduction := pinnedReduction P₀ E₀ hc hs hl
  cycles := P₀.represents B₂ hY hc hs hl

end Langlands.Endoscopy.Weighted.CoveringLevi.MatchedPinning

import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerIndex
import Langlands.Stabilization.Local.Weighted.Expansions.EndoscopicCoefficient

/-! # Centralizer descent of a class of endoscopic logarithmic coefficients -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm Langlands.Endoscopy.Weighted.LogGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

variable {A : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {X : CoefficientTransfer p L F I K}
  {N : ℕ} (R : EndoscopicRow.{u,v,w,x,y} X N) (J : Submodule ℤ (I → ℤ))

namespace EndoscopicRow

/-- Index by the contributing parameter and its unique class above `J`. -/
abbrev Slots := Σ i : R.U, ↥(R.above i J)

abbrev Ambient := rationalU F N R.S R.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p R.r)

abbrev Primed (s : R.Slots J) := rationalU F N (R.S' s.1) R.n s.2.val ⊗[ℂ]
  (stableFibre X.p' X.s ⧸ stableAnn X.p' X.s (R.r' s.1))

def stableTerm (s : R.Slots J) :=
  R.smaller s.1 s.2.val (Finset.mem_filter.mp s.2.property).1

def transferTerm (s : R.Slots J) : R.Primed J s →ₗ[ℂ] R.Ambient J :=
  TensorProduct.map (R.pull s.1 J s.2) (X.quotient R.r (R.E s.1) (R.r' s.1) (R.square s.1))

end EndoscopicRow

/-- Signed ordinary orbital weights, in the same coordinates and with the
same induction quotient as the endoscopic coefficient. -/
structure OrbitalWeights where
  ι : Type z
  basis : Module.Basis ι ℂ (geometricAt A p)
  weight : ι → Finset (I → ℤ) → ℝ
  mem : ∀ J j, germ F I (rationalClassSum F N R.S R.n J (weight j)) ∈ rationalU F N R.S R.n J

variable {R} in
def OrbitalWeights.rho (O : OrbitalWeights.{u,v,w,x,y,z} R) :=
  rationalRhoJ F N p R.r O.basis R.S R.n J O.weight (O.mem J)

/-- The descent maps and the two auxiliary normalizations of III.7.1.
The target for `compare` is in common barred coordinates after passage
through the simply connected covers. -/
structure CentralizerReduction (δ : stableFibre X.p' X.s) where
  B : Type x
  [finiteB : Fintype B]
  project : R.Slots J → B
  onto : Function.Surjective project
  diagram : R.Slots J → CentralizerSquare.{a}
  fibre : ∀ s, Nonempty ({t // project t = project s} ≃ (diagram s).project.ker)
  index : ∀ s, matrixEndoscopicFactor L.datum (R.E s.1).datum = (diagram s).i
  barredIndex : B → ℂ
  lower : ∀ s, (diagram s).lowerWeight = barredIndex (project s)
  Y : Type x
  [finiteY : Fintype Y]
  base : Y
  coeff : Y → ℂ
  Δ : Y → ℂ
  nonzero : ∀ j, Δ j ≠ 0
  Δ' : R.Slots J → Y → ℂ
  d : R.Slots J → ℂ
  normalize : ∀ s, d s * Δ' s base = Δ base
  conjugacy : ∀ s j, Δ' s j * Δ base = Δ' s base * Δ j
  V : Type b
  [addV : AddCommGroup V]
  [modV : Module ℂ V]
  σ : B → V
  T : R.Slots J → Type b
  [addT : ∀ s, AddCommGroup (T s)]
  [modT : ∀ s, Module ℂ (T s)]
  τ : ∀ s, T s
  stableDesc : ∀ s, T s →ₗ[ℂ] R.Primed J s
  compare : ∀ s, T s →ₗ[ℂ] V
  push : Y → V →ₗ[ℂ] R.Ambient J
  stable : ∀ s, R.stableTerm J s δ = ((diagram s).e * d s) • stableDesc s (τ s)
  descent : ∀ s, R.transferTerm J s (stableDesc s (τ s)) =
    ∑ j, (coeff j * (Δ' s j / Δ j)) • push j (compare s (τ s))
  component : Y → geometricAt A p
  transfer : X.fibre δ = ∑ j, coeff j • component j

attribute [instance] CentralizerReduction.finiteB CentralizerReduction.finiteY
  CentralizerReduction.addV CentralizerReduction.modV CentralizerReduction.addT
  CentralizerReduction.modT

namespace CentralizerReduction

variable {R J} {δ : stableFibre X.p' X.s} (C : CentralizerReduction.{u,v,w,x,y,a,b} R J δ)

/-- The individual nonstandard comparison of III.7.1(2), after the cover maps. -/
def Nonstandard (s : R.Slots J) : Prop :=
  C.compare s (C.τ s) = (C.diagram s).c⁻¹ • C.σ (C.project s)

/-- The barred sum of III.7.1(13) after the center calculation. -/
def barred := ∑ j, C.barredIndex j • C.σ j

/-- Untwisted comparison followed by the ordinary descent of III.4.1.
For an empty barred class set this requires ordinary vanishing. -/
def Ordinary (O : OrbitalWeights.{u,v,w,x,y,z} R) : Prop :=
  ∀ j, C.push j C.barred = O.rho J (C.component j)

end CentralizerReduction

/-- The tensor calculation in III.7.1, with the comparisons on the nonstandard
triples and the untwisted centralizers exposed separately. -/
def CentralizerReductionStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index) (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ) (I K : Type) [Fintype I] [Fintype K]
    (L : WeightedTransfer A W) (X : CoefficientTransfer p L F I K)
    (R : EndoscopicRow.{u,v,w,x,y} X N) (J : Submodule ℤ (I → ℤ))
    (δ : stableFibre X.p' X.s) (C : CentralizerReduction.{u,v,w,x,y,a,b} R J δ),
    (IsEmpty C.B → rhoEndoscopicJ R J δ = 0) ∧
    (∀ s j, C.d s * (C.Δ' s j / C.Δ j) = 1) ∧
    ((∀ s, C.Nonstandard s) →
      rhoEndoscopicJ R J δ = ∑ j, C.coeff j • C.push j C.barred) ∧
    ((∀ s, C.Nonstandard s) → ∀ O : OrbitalWeights.{u,v,w,x,y,z} R, C.Ordinary O →
      rhoEndoscopicJ R J δ = O.rho J (X.fibre δ))

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReductionStatement

import Langlands.Stabilization.Local.Weighted.Expansions.InducedComparison

/-! # Class comparison away from exceptional maximal terms -/

noncomputable section
open Classical Filter Langlands.Endoscopy.Weighted.LogGerm
open Langlands.Endoscopy.SimultaneousTransfer Langlands.Endoscopy.Weighted.OrbitalGerm
open scoped TensorProduct

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b h

variable {A : Tests.{u,v}} {p : Filter A.Index} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {N : ℕ} {I K : Type} [Fintype I] [Fintype K]
  {L : WeightedTransfer A W} {X : CoefficientTransfer p L F I K}
  {R : EndoscopicRow.{u,v,w,x,y} X N}
  (O : OrbitalWeights.{u,v,w,x,y,z} R) (δ : stableFibre X.p' X.s)

/-- In the identity convention, regard the transferred distribution as stable
on the source and take the nonidentity terms of the stable recursion there. -/
structure IdentityTerms where
  s : A.Index → A.Index →₀ ℂ
  v : stableFibre p s
  transfer : forgetStable p s v = X.fibre δ
  T : Type x
  [finite : Fintype T]
  E : T → WeightedTransfer R.B W
  S : T → Finset (I → ℤ)
  B : T → Tests.{u,v}
  r : ∀ i, (B i).Q →ₗ[ℂ] A.Q
  hU : ∀ J (i : {i // contributes E S R.n J i}),
    rationalU F N (S i.val) R.n J ≤ rationalU F N R.S R.n J
  ha : ∀ J (i : {i // contributes E S R.n J i}), orbitalAnn p (r i.val) ≤ orbitalAnn p R.r
  smaller : ∀ J (i : {i // contributes E S R.n J i}), stableFibre p s →ₗ[ℂ]
    rationalU F N (S i.val) R.n J ⊗[ℂ] (geometricAt A p ⧸ orbitalAnn p (r i.val))

attribute [instance] IdentityTerms.finite

def IdentityTerms.recursion (D : IdentityTerms (R := R) δ) :
    StableRow.{u,v,w,x,y,z} p D.s F N I W where
  B := R.B
  r := R.r
  κ := O.ι
  D := O.basis
  S := R.S
  n := R.n
  b := O.weight
  hb := O.mem
  U := D.T
  E := D.E
  S' := D.S
  B' := D.B
  r' := D.r
  hU := D.hU
  ha := D.ha
  smaller := D.smaller

/-- For an exceptional parameter the image of the full primed root lattice
contains all the ambient roots. -/
def EndoscopicRow.CoversRoots (R : EndoscopicRow.{u,v,w,x,y} X N) (i : R.U) : Prop :=
  ∀ α ∈ R.S, α ∈ (Submodule.span ℤ (R.S' i : Set (K → ℤ))).map (integralPull X.M)

/-- Alternatives of III.7.4. The nonstandard comparison for an exceptional
parameter is required only if its primed class misses some primed root. -/
inductive ClassReduction (exceptional : R.U → Prop)
  | identity (D : IdentityTerms (R := R) δ)
  | induced (U : InducedCase.{u,v,w,x,y,z,a,b,h} O δ)
      (proper : U.ProperComparison) (stable : ∀ J ∈ classes R.S R.n, U.StableInduction J)
  | centralizer (covers : ∀ i, exceptional i → R.CoversRoots i)
      (C : ∀ J, J ∈ classes R.S R.n → CentralizerReduction.{u,v,w,x,y,a,b} R J δ)
      (ordinary : ∀ J hJ, (C J hJ).Ordinary O)
      (nonstandard : ∀ J hJ (s : R.Slots J),
        (exceptional s.1 → ∃ β ∈ R.S' s.1, β ∉ s.2.val) → (C J hJ).Nonstandard s)

variable {O δ} {exceptional : R.U → Prop}

/-- The II.3.8 tensor, with the identity summand taken in the ordinary quotient. -/
def ClassReduction.rho (D : ClassReduction.{u,v,w,x,y,z,a,b,h} O δ exceptional)
    (J : Submodule ℤ (I → ℤ)) : R.Ambient J :=
  match D with
  | .identity T => rhoIdentityJ (T.recursion O δ) J T.v
  | .induced .. | .centralizer .. => rhoEndoscopicJ R J δ

/-- A nonmaximal class avoids every exceptional maximal primed class.
Without exceptional parameters the comparison holds for all classes. -/
def ClassComparisonStatement : Prop :=
  ∀ (A : Tests.{u,v}) (p : Filter A.Index) (W : Type w) [Group W] [TopologicalSpace W]
    (F : Type y) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (N : ℕ), 0 < N →
  ∀ (I K : Type) [Fintype I] [Fintype K] (L : WeightedTransfer A W)
    (X : CoefficientTransfer p L F I K) (R : EndoscopicRow.{u,v,w,x,y} X N)
    (O : OrbitalWeights.{u,v,w,x,y,z} R) (δ : stableFibre X.p' X.s)
    (exceptional : R.U → Prop) (D : ClassReduction.{u,v,w,x,y,z,a,b,h} O δ exceptional)
    (G : Submodule ℤ (I → ℤ)), G ∈ classes R.S R.n → (∀ α ∈ R.S, α ∈ G) →
    ∀ J ∈ classes R.S R.n, J ≠ G ∨ (∀ i, ¬exceptional i) →
      (∀ s : R.Slots J, exceptional s.1 → R.CoversRoots s.1 → ∃ β ∈ R.S' s.1, β ∉ s.2.val) ∧
      D.rho J = O.rho J (X.fibre δ)

end Langlands.Stabilization.Local.Weighted.Expansions

#check Langlands.Stabilization.Local.Weighted.Expansions.ClassReduction.rho
#check Langlands.Stabilization.Local.Weighted.Expansions.ClassComparisonStatement

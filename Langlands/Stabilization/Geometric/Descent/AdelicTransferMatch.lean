import Langlands.Stabilization.Geometric.Descent.AdelicParameterMass
import Langlands.Stabilization.Geometric.Descent.UnipotentTransferRows

/-! # The unipotent coefficient and transfer identities in each rational class -/

noncomputable section

open Langlands.Global Langlands.GroupScheme Filter
open scoped CategoryTheory.MonObj Classical

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1500000
set_option maxRecDepth 4000

universe v w r s t l

namespace Langlands.Stabilization.Geometric.Descent

namespace Parameter.RationalTerm

open _root_.AlgebraicGeometry Langlands.Galois
open Langlands.Endoscopy.Generic Langlands.Endoscopy.Parameter
open GroupScheme.AlgebraicFundamentalGroup Singular Coefficient Elliptic
open Elliptic.KottwitzBoundaryProof

attribute [local instance] torus_smooth

variable {F : Type} [Field F] [NumberField F] {C : Component F} {x : C.points}
    (P : RationalTerm.{s} C x)

local notation "Z" => AdelicallyConjugateClasses (F := F) (G := C.G) x

/-- Parameter weight before the transfer factors. -/
def weight : ℂ :=
  (tamagawaFactor (chosenChoice F P.I P.hI) : ℂ) *
    (tamagawaFactor (chosenChoice F P.B.H P.B.quasiSplit.isConnectedReductive) : ℂ)⁻¹ *
    (Nat.card P.B.D.Out : ℂ)⁻¹

/-- The phase at this rational class times the two transfer factors. -/
def factor (z : Z) (u : P.U) : ℂ := by
  let := C.reductive.isAffineHom
  let := P.hI.smooth
  let := P.hI.isAffineHom
  let := P.hI.connectedSpace
  let := P.I.geometricallyConnected_of_connected
  exact P.H.phase P.hi ⟨(MatchedPair.base P.h).cocycle, MatchedPair.cocycle_local C.reductive P.h⟩ z *
    (P.theta * P.delta u)

/-- Contribution of an individual unipotent term. -/
def entry (z : Z) (u : P.U) : ℂ := P.weight * P.coeff u * P.factor z u

theorem value_eq_finsum (z : Z) : P.value z = ∑ᶠ u, P.entry z u := by
  unfold value reference entry weight factor
  simp only [mul_finsum]
  apply finsum_congr
  intro u
  ring

private theorem sum_partial {X : Type l} [Fintype X] {J : Type t} {U : J → Type s}
    (f : X → ℂ) (p : X → Option (Σ j, U j)) (hp : ∀ x, p x = none → f x = 0) :
    ∑ x, f x = ∑ᶠ j, ∑ᶠ u : U j, ∑ x with p x = some ⟨j, u⟩, f x := by
  let g := fun a => ∑ x with p x = a, f x
  let k := fun a => g (some a)
  have hg : (Function.support g).Finite := (Finset.univ.image p).finite_toSet.subset
    (Finset.univ.support_of_fiberwise_sum_subset_image f p)
  have hk : (Function.support k).Finite := hg.preimage (Option.some_injective _).injOn
  have h0 : g none = 0 := Finset.sum_eq_zero fun x hx => hp x (Finset.mem_filter.mp hx).2
  have hu (j : J) : (Function.support fun u : U j => k ⟨j, u⟩).Finite :=
    hk.preimage (show Function.Injective (Sigma.mk j : U j → Σ a, U a) by
      intro a b e
      exact eq_of_heq (Sigma.mk.inj e).2).injOn
  have hj : (Function.support fun j => ∑ᶠ u : U j, k ⟨j,u⟩).Finite := by
    apply (hk.image Sigma.fst).subset
    intro j h
    by_contra hn
    apply h
    exact finsum_eq_zero_of_forall_eq_zero fun u => by_contra fun h' => hn ⟨⟨j,u⟩, h', rfl⟩
  calc
    ∑ x, f x = ∑ᶠ a, g a := (finsum_sum_filter p Finset.univ f).symm
    _ = ∑ᶠ a, k a := by rw [finsum_option (f := g) hk, h0, zero_add]
    _ = ∑ᶠ j, ∑ᶠ u : U j, k ⟨j,u⟩ := by
      rw [← tsum_eq_finsum (L := SummationFilter.unconditional _) hk,
        (summable_of_hasFiniteSupport hk).tsum_sigma,
        ← tsum_eq_finsum (L := SummationFilter.unconditional _) hj]
      exact tsum_congr fun j => tsum_eq_finsum (hu j)

variable {J : Type t} (A : J → RationalTerm.{s} C x)
    (z : AdelicallyConjugateClasses (F := F) (G := C.G) x)
    {X : Type l} [Fintype X] (coeff transfer : X → ℂ)

/-- Match the finite transfer rows to parameter and unipotent indices.
The normalization of the transfer is included in the coefficient sum. -/
structure Assignment where
  target : X → Option (Σ j, (A j).U)
  scale : X → ℂ
  outside : ∀ i, target i = none → coeff i * transfer i = 0
  coefficient : ∀ j u, (∑ i with target i = some ⟨j,u⟩, coeff i * scale i) =
    (A j).weight * (A j).coeff u
  factors : ∀ i j u, target i = some ⟨j,u⟩ → coeff i ≠ 0 → transfer i = scale i * (A j).factor z u

variable {A z coeff transfer}

theorem Assignment.fibre (M : Assignment A z coeff transfer) (j : J) (u : (A j).U) :
    (∑ i with M.target i = some ⟨j,u⟩, coeff i * transfer i) = (A j).entry z u := by
  rw [entry, ← M.coefficient, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i hi => ?_
  by_cases h : coeff i = 0
  · simp [h]
  rw [M.factors i j u (Finset.mem_filter.mp hi).2 h, mul_assoc]

theorem Assignment.sum (M : Assignment A z coeff transfer) :
    ∑ i, coeff i * transfer i = ∑ᶠ j, (A j).value z := by
  rw [sum_partial _ M.target M.outside]
  apply finsum_congr
  intro j
  rw [value_eq_finsum]
  exact finsum_congr (M.fibre j)

end Parameter.RationalTerm

namespace MeasuredOrbit.AdelicParameters

open RationalFibre Parameter

variable {F : Type} [Field F] [NumberField F] {G Q : GlobalKGroup F}
    {S : Finset (Place F)} {q : GlobalCentralExtension G Q} {χ : q.globalKernel.Character}
    {T : GeometricTests χ S} {A : DistributionBasis χ S T} {e : A.Γ}
    {C : CoefficientFamilies.{0,v,w,r} A} {P : CoefficientSystem.{0,v,w,r} F} {W : P.Resolved}
    {B : W.RawFamilies}
    {h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases}

/-- It suffices to match the proper and residual rows on a single presentation
for each rational class over each bounded anchor. -/
def HasAssignments (B : W.RawFamilies)
    (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
    (e : A.Γ) (R : AdelicParameters.{s,t} (B.K h) (A.semisimple e)) : Prop :=
  ∀ a ha z, ∃ Y : Presentation B h (e := e) ((R.anchor a).adelicBlockEquiv z).val,
    Nonempty (RationalTerm.Assignment (R.term a ha) z Y.X.C.unipotentCoeff
      (fun i => Y.X.atLabel e (Y.X.D.transfer (Y.X.C.unipotentLabel i))))

theorem matches_of_assignments (R : AdelicParameters.{s,t} (B.K h) (A.semisimple e))
    (O : MassLabel B h e) (hQ : Q.toMultipleGroup.SimplyConnectedDerived)
    (hn : ¬ CentralΓ q A e) (ih : SmallerUnipotentComparison W G)
    (hr : ∀ d : RationalFibre q (A.semisimple e),
      fibreWeight q (A.semisimple e) (q.imageLevels (B.K h)) (fun u => u.val.2.rep) d ≠ 0 →
        Nonempty (BoundedRep (B.K h) d))
    (hm : R.HasAssignments B h e) : R.Matches B h e := by
  apply (R.matches_iff O hQ hn ih hr).mpr
  intro a ha z
  obtain ⟨Y, ⟨M⟩⟩ := hm a ha z
  exact ⟨Y, (Y.X.atLabel_transfer e).trans M.sum⟩

theorem eventually_sum_of_assignments (q : GlobalCentralExtension G Q)
    (hQ : Q.toMultipleGroup.SimplyConnectedDerived) :
    ∀ᶠ S : Finset (Place F) in atTop,
    ∀ {P : CoefficientSystem.{0,v,w,r} F} {W : P.Resolved} (B : W.RawFamilies)
      {χ : q.globalKernel.Character} {T : GeometricTests χ S} {A : DistributionBasis χ S T}
      {C : CoefficientFamilies.{0,v,w,r} A}
      (h : (⟨G, q.globalKernel, χ, S, T, A, C⟩ : CoefficientCase F) ∈ W.cases)
      (e : A.Γ), MassLabel B h e → ¬ CentralΓ q A e → SmallerUnipotentComparison W G →
      ∀ R : AdelicParameters.{s,t} (B.K h) (A.semisimple e), R.HasAssignments B h e →
        (Function.support R.row).Finite ∧ C.aEll e = ∑ᶠ a, R.row a := by
  filter_upwards [RationalFibre.eventually_boundedRep q inducedClassNumber rationalComponentRatio]
    with S hs
  intro P W B χ T A C h e O hn ih R hm
  have hr := hs T.arch (B.K h) (B.source h).good
    (fun i => integral_of_adelicLevels (H := G) (i := i) ((B.source h).adelic i)) χ (A.semisimple e)
  exact R.sum O hQ hn ih hr (R.matches_of_assignments O hQ hn ih hr hm)

end MeasuredOrbit.AdelicParameters

end Langlands.Stabilization.Geometric.Descent

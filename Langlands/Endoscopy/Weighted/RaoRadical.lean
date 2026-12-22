import Langlands.Endoscopy.Weighted.LocalExponential
import Langlands.Endoscopy.Weighted.RadicalTerms

/-! # Filtered exponential coordinates and Haar measure on the outer radical -/

noncomputable section
open Classical Topology MeasureTheory
open Langlands.GroupScheme
open scoped CategoryTheory.MonObj Langlands.GroupScheme.Lie.FieldLie
open scoped Langlands.Endoscopy.Weighted.RationalLie

namespace Langlands.Endoscopy.Weighted.Unramified

universe t

attribute [local instance] radicalTop radicalMeasurable

variable {I : Type} [Fintype I] {F : Type t} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {S : Finset (I → ℤ)}

private local instance : MeasurableSpace F := borel F

/-- Exponential coordinates in the given basis. Multiplication is polynomial
and triangular along a flag preserved by inverse conjugation. The length
bound is uniform but the flag may depend on the Levi element. -/
def RadicalOrbit.FilteredExp (R : RadicalOrbit F S)
    (E : (Fin R.n → F) ≃ₜ RationalPoint.unipotent R.χ) : Prop :=
  let v := fun x => (R.basis.equivFun.symm x : RationalLie.Space R.G)
  (∀ x, IsLieExponential R.G (v x) (E x).val) ∧
  (∀ x, E (-x) = (E x)⁻¹) ∧
  (∃ p : Fin R.n → MvPolynomial (Fin R.n ⊕ Fin R.n) F, ∀ x y i,
    E.symm (E x * E y) i = MvPolynomial.eval (Sum.elim x y) (p i)) ∧
  ∃ d : ℕ, ∀ g : RationalPoint.levi R.χ,
    ∃ (A : Module.End F (Fin R.n → F)) (W : ℕ → Submodule F (Fin R.n → F)),
      (∀ x, v (A x) = (g : rationalPoints R.G)⁻¹ • v x) ∧
      (∀ x, E (A x) = RationalPoint.leviConj R.χ g⁻¹ (E x)) ∧
      W 0 = ⊤ ∧ W d = ⊥ ∧ Antitone W ∧
      (∀ i, (W i).map A = W i) ∧
      ∀ i x y s t, s ∈ W i → t ∈ W i →
        E.symm (E (x+s) * E (y+t)) - E.symm (E x * E y) - (s+t) ∈ W (i+1)

/-- The product of the two vector variables and the radical has a single
additive Haar coordinate, with no choice of a scale for the incoming Haar
measures. The last block is the logarithm in the given radical basis. -/
def RaoRadicalStatement : Prop :=
  ∀ {F : Type t} [Field F] [CharZero F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {I : Type} [Fintype I] {S : Finset (I → ℤ)}
    (R : RadicalOrbit F S) [IsTopologicalGroup (rationalPoints R.G)],
    ∃ E : (Fin R.n → F) ≃ₜ RationalPoint.unipotent R.χ, R.FilteredExp E ∧
      ∀ (α β : Type) [Fintype α] [Fintype β],
        ∃ e : (((α → F) × (β → F)) × RationalPoint.unipotent R.χ) ≃ᵐ
            ((α ⊕ β) ⊕ Fin R.n → F),
          Continuous e ∧ Continuous e.symm ∧
          (∀ x y z, e ((x,y), E z) = Sum.elim (Sum.elim x y) z) ∧
          ∀ (dx : Measure (α → F)) [dx.IsAddHaarMeasure]
            (τ : Measure (β → F)) [τ.IsAddHaarMeasure]
            (du : Measure (RationalPoint.unipotent R.χ)) [du.IsHaarMeasure] [SigmaFinite du],
            ∃ dz : Measure ((α ⊕ β) ⊕ Fin R.n → F), dz.IsAddHaarMeasure ∧
              MeasurePreserving e ((dx.prod τ).prod du) dz

end Langlands.Endoscopy.Weighted.Unramified

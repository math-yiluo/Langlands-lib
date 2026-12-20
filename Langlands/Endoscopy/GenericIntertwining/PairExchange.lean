import Langlands.Endoscopy.GenericIntertwining.PairMaximal

/-! # Restriction of scalars in a block exchange -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining

open Filter Langlands.LocalFactor Langlands.LocalFactor.CommonClosure
open Langlands.LocalFactor.CommonClosureWeilDeligne Langlands.LocalFactor.CommonClosureSpectral
open Langlands.LocalFactor.CommonClosureGammaAnalytic Langlands.LocalFactor.NonabelianSystem
open scoped Topology

universe u v

variable {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p) (E : Extension F)

/-- A single tensor over an extension with its choice of Frobenius at both levels. -/
structure PairExchange where
  L : InversionField F E
  Φ : GeometricFrobenius F E
  Ψ : GeometricFrobenius F L.val
  tensor : RegularPair.{u,v} F L.val Ψ

variable (e : ReciprocityFamily F) (ε : Assignment.{u,v} F) (hε : IsSystem F e ε)
  (ψ : AdditiveCharacter F E) (μ : SelfDualMeasure F E ψ)
  (ν : ∀ k : InversionField F E, SelfDualMeasure F k.val
    (traceCharacter F E k.val k.property ψ))

namespace PairExchange

variable (x : PairExchange.{u,v} F E)

def first : GradedPair.{u,v} F E :=
  GradedPair.induced F E x.L.val x.L.property (x.tensor.first F x.L.val x.Ψ)

def factor : GradedFactor := x.tensor.factor F x.L.val x.Ψ e ε hε
  (traceCharacter F E x.L.val x.L.property ψ) (ν x.L)

def correction : ℂˣ := InversionField.constants F E e ε hε ψ μ ν x.L ^
  x.tensor.A.toFiniteRepresentation.rank

/-- One split rank-one field label per root of the exchange over the extension. -/
def line (d : ℂ) : ArthurLine (InversionField F E) where
  roots := List.replicate x.tensor.A.toFiniteRepresentation.rank (.sl x.L)
  L z t := (pairDenominator F E (first F E x).pair x.Φ (t + d * z))⁻¹
  epsilon z t := (GradedPair.epsilon F E e ε hε ψ μ x.Φ (first F E x) (t + d * z) : ℂ)

def inducedGamma : ℂ → ℂ :=
  gammaExpression F e ε hε E ψ μ.val (first F E x).pair (first F E x).cont x.Φ

def grades : List ShahidiGrade := [⟨1, by decide, inducedGamma F E e ε hε ψ μ x⟩]

theorem gamma_eq (s : ℂ) : inducedGamma F E e ε hε ψ μ x s =
    (correction F E e ε hε ψ μ ν x : ℂ) * (factor F E e ε hε ψ ν x).gamma s := by
  have h := GradedPair.gamma_induced F E x.L.val x.L.property e ε hε ψ μ (ν x.L)
    x.Φ x.Ψ (Inductive.systemInductionCorrection F) inducedPairFactors
    (x.tensor.first F x.L.val x.Ψ) s
  change gammaExpression _ _ _ _ _ _ _ _ _ _ ((↑(1 : ℕ) : ℂ) * s) =
    _ ^ x.tensor.A.toFiniteRepresentation.rank *
      gammaExpression _ _ _ _ _ _ _ _ _ _ ((↑(1 : ℕ) : ℂ) * s) at h
  rw [Nat.cast_one, one_mul] at h
  rw [correction, Units.val_pow_eq_pow_val]
  exact h

variable (d : ℂ) (hd : d ≠ 0)

theorem weyl : (line F E e ε hε ψ μ x d).weyl (InversionField.constants F E e ε hε ψ μ ν) =
    correction F E e ε hε ψ μ ν x := by
  simp only [line, ArthurLine.weyl, List.map_replicate, List.prod_replicate]
  rfl

/-- The Weyl and gamma corrections cancel at every point of the parameter line. -/
theorem shahidi_eq (z : ℂ) : (line F E e ε hε ψ μ x d).shahidi
    (InversionField.constants F E e ε hε ψ μ ν) (grades F E e ε hε ψ μ x) d z =
    ((factor F E e ε hε ψ ν x).step 1 1 d hd).coefficient z := by
  simp only [ArthurLine.shahidi, weyl, grades, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, ShahidiGrade.eval, Nat.cast_one, one_mul, mul_one,
    gamma_eq F E e ε hε ψ μ ν x, inv_mul_cancel_left₀ (Units.ne_zero _),
    GradedFactor.coefficient, div_one, Units.val_one]

/-- In the Arthur scalar the same correction occurs in both the Weyl
constant and the epsilon value. -/
theorem matches_step : (line F E e ε hε ψ μ x d).Matches
    (InversionField.constants F E e ε hε ψ μ ν) ((factor F E e ε hε ψ ν x).step 1 1 d hd)
    (correction F E e ε hε ψ μ ν x) where
  weyl := by
    rw [weyl, show ((factor F E e ε hε ψ ν x).step 1 1 d hd).lambda = 1 from rfl, mul_one]
  L₀ := by
    filter_upwards with z
    have h := (inducedPairFactors F E x.L.val x.L.property x.tensor.A x.tensor.cont
      x.Φ x.Ψ (d * z)).1
    change pairDenominator F E (first F E x).pair x.Φ (d * z) = _ at h
    simp only [line, zero_add, h]
    rfl
  L₁ := by
    filter_upwards with z
    exact congrArg Inv.inv (inducedPairFactors F E x.L.val x.L.property x.tensor.A x.tensor.cont
      x.Φ x.Ψ (1 + d * z)).1
  eps := by
    filter_upwards with z
    have h := GradedPair.epsilon_induced F E x.L.val x.L.property e ε hε ψ μ (ν x.L)
      x.Φ x.Ψ (Inductive.systemInductionCorrection F) inducedPairFactors
      (x.tensor.first F x.L.val x.Ψ) (d * z)
    change GradedPair.epsilon F E e ε hε ψ μ x.Φ (first F E x) (d * z) = _ at h
    simp only [line, zero_add, h, GradedFactor.step, SpectralStep.atom,
      SpectralEpsilon.scale, one_mul, Units.val_mul]
    rfl

end PairExchange

namespace PairMaximal

variable (x : PairMaximal.{u,v} F E)

def tensorExchange : PairExchange.{u,v} F E := ⟨x.L, x.Φ, x.Ψ, x.tensor⟩

/-- The pointwise comparison needed on a chamber of convergence away from zero. -/
theorem shahidi_eq (d : ℂ) (hd : d ≠ 0) (z : ℂ) :
    (line F E e ε hε ψ μ x d).shahidi (InversionField.constants F E e ε hε ψ μ ν)
      (grades F E e ε hε ψ μ x) d z = ((maximal F E e ε hε ψ μ ν x).step d hd).coefficient z := by
  have hg := PairExchange.gamma_eq F E e ε hε ψ μ ν (tensorExchange F E x) (d * z)
  have hc : PairExchange.correction F E e ε hε ψ μ ν (tensorExchange F E x) =
      (maximal F E e ε hε ψ μ ν x).lambda₀ := by
    dsimp only [PairExchange.correction, tensorExchange]
    rw [x.dim]
    rfl
  rw [hc] at hg
  rw [ClassicalMaximal.coefficient, Units.val_div_eq_div_val]
  simp only [ArthurLine.shahidi, grades, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, ShahidiGrade.eval, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one]
  change ((maximal F E e ε hε ψ μ ν x).weyl : ℂ)⁻¹ *
    (PairExchange.inducedGamma F E e ε hε ψ μ (tensorExchange F E x) (d * z) *
      (maximal F E e ε hε ψ μ ν x).second.gamma (2 * (d * z))) = _
  rw [hg, div_eq_mul_inv]
  change _ * ((_ * (maximal F E e ε hε ψ μ ν x).tensor.gamma (d * z)) * _) = _
  ring

end PairMaximal

end Langlands.Endoscopy.GenericIntertwining

import Langlands.Endoscopy.GenericIntertwining.ArchimedeanExchange

/-! # Two adjoint grades in the archimedean maximal calculation -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean Filter
open scoped Topology

universe u

/-- The first grade can come from an extension. The second is already over
 the ground field. The inversion roots determine the full Weyl factor. -/
structure Maximal {κ : Type u} (lam : κ → ℂˣ) where
  tensor : TensorGrade lam
  second : GradedFactor
  k : ℕ
  n₀ : ℕ
  dim : tensor.rank = k * n₀
  roots : List (RankOneFields κ)

namespace Maximal

variable {κ : Type u} {lam : κ → ℂˣ}

def ofReal (a : ℝˣ) (c : NNReal) (hc : 0 < c) (X Y Z : RealBlocks)
    (roots : List (RankOneFields RootField)) : Maximal (constants a c hc) where
  tensor := TensorGrade.ofReal a c hc (X.pair Y.dual)
  second := Z.grade a c hc
  k := realRank X.blocks
  n₀ := realRank Y.blocks
  dim := TensorGrade.real_pair_rank X Y
  roots := roots

def ofComplex (a : ℂˣ) (c : NNReal) (hc : 0 < c) (X Y Z : ComplexBlocks)
    (roots : List (RankOneFields Unit)) : Maximal (fun _ : Unit => (1 : ℂˣ)) where
  tensor := TensorGrade.ofComplex a c hc (X.pair Y.dual)
  second := Z.grade a c hc
  k := X.blocks.length
  n₀ := Y.blocks.length
  dim := TensorGrade.complex_pair_rank X Y
  roots := roots

def ofUnitary (a : ℝˣ) (c : NNReal) (hc : 0 < c) (h : ArchimedeanProductStatement)
    (X Y : ComplexBlocks) (Z : RealBlocks) (roots : List (RankOneFields RootField)) :
    Maximal (constants a c hc) where
  tensor := TensorGrade.ofInduced a c hc h (X.pair Y.dual)
  second := Z.grade a c hc
  k := X.blocks.length
  n₀ := Y.blocks.length
  dim := TensorGrade.complex_pair_rank X Y
  roots := roots

variable (x : Maximal lam)

def line (d : ℂ) : ArthurLine κ where
  roots := x.roots
  L z t := (x.tensor.ground.L.L.denominator (t + d * z) *
    x.second.L.L.denominator (t + 2 * (d * z)))⁻¹
  epsilon z t := (x.tensor.ground.eps.val (t + d * z) : ℂ) *
    (x.second.eps.val (t + 2 * (d * z)) : ℂ)

def grades : List ShahidiGrade :=
  [⟨1, by decide, x.tensor.ground.gamma⟩, ⟨2, by decide, x.second.gamma⟩]

def maximal : ClassicalMaximal where
  tensor := x.tensor.source
  second := x.second
  k := x.k
  n₀ := x.n₀
  extension := lam x.tensor.field
  weyl := (x.roots.map (RankOneFields.factor lam)).prod

theorem correction : x.tensor.correction = x.maximal.lambda₀ := by
  rw [TensorGrade.correction, x.dim]
  rfl

variable (d : ℂ) (hd : d ≠ 0)

theorem shahidi_eq (z : ℂ) : (x.line d).shahidi lam x.grades d z =
    (x.maximal.step d hd).coefficient z := by
  rw [ClassicalMaximal.coefficient, Units.val_div_eq_div_val]
  simp only [ArthurLine.shahidi, grades, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, ShahidiGrade.eval, Nat.cast_one, Nat.cast_ofNat, one_mul, mul_one,
    x.tensor.gamma_eq, x.correction]
  change (x.maximal.weyl : ℂ)⁻¹ * (((x.maximal.lambda₀ : ℂ) * x.maximal.tensor.gamma (d * z)) *
    x.maximal.second.gamma (2 * (d * z))) = _
  rw [div_eq_mul_inv]
  ring

theorem matches_step : (x.line d).Matches lam (x.maximal.step d hd) 1 where
  weyl := by
    simp only [ClassicalMaximal.step, SpectralStep.mul, GradedFactor.step, SpectralStep.atom,
      one_mul, mul_one]
    rfl
  L₀ := by
    filter_upwards with z
    simp only [line, x.tensor.direct, zero_add, ← mul_assoc (2 : ℂ)]
    rfl
  L₁ := by
    filter_upwards with z
    simp only [line, x.tensor.direct, ← mul_assoc (2 : ℂ)]
    rfl
  eps := by
    filter_upwards with z
    have h := x.tensor.eps (d * z)
    rw [← TensorGrade.correction, x.correction] at h
    simp only [line, zero_add, h, ClassicalMaximal.step, SpectralStep.mul, GradedFactor.step,
      SpectralStep.atom, SpectralEpsilon.scale, Units.val_one, Units.val_mul, one_mul,
      mul_assoc (2 : ℂ)]
    rfl

include hd in
theorem product_limit :
    Tendsto ((x.line d).shahidi lam x.grades d * (x.line d).scalar lam)
      (𝓝[≠] 0) (𝓝 (x.maximal.ratio : ℂ)) := by
  apply (x.maximal.product_limit d hd).congr'
  filter_upwards [(x.matches_step d hd).scalar] with z hz
  simp only [Pi.mul_apply, x.shahidi_eq d hd, hz]

end Maximal
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

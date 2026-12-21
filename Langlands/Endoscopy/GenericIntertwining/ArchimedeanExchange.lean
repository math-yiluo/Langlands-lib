import Langlands.Endoscopy.GenericIntertwining.ArchimedeanInduction

/-! # Exchange of archimedean blocks and cancellation of the extension constant -/

noncomputable section

namespace Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

open Langlands.LocalFactor.Archimedean Filter
open scoped Topology

universe u

/-- The tensor constituent over its field of definition and after induction to
the ground field. `rank` counts dimensions before induction. -/
structure TensorGrade {κ : Type u} (lam : κ → ℂˣ) where
  field : κ
  rank : ℕ
  source : GradedFactor
  ground : GradedFactor
  direct : ground.L = source.L
  dual : ground.dual = source.dual
  eps : ∀ s, ground.eps.val s = lam field ^ rank * source.eps.val s

namespace TensorGrade

variable {κ : Type u} {lam : κ → ℂˣ}

def same (k : κ) (hk : lam k = 1) (n : ℕ) (g : GradedFactor) : TensorGrade lam where
  field := k
  rank := n
  source := g
  ground := g
  direct := rfl
  dual := rfl
  eps s := by rw [hk, one_pow, one_mul]

def ofReal (a : ℝˣ) (c : NNReal) (hc : 0 < c) (X : RealBlocks) :
    TensorGrade (constants a c hc) :=
  same .real rfl (realRank X.blocks) (X.grade a c hc)

def ofComplex (a : ℂˣ) (c : NNReal) (hc : 0 < c) (X : ComplexBlocks) :
    TensorGrade (fun _ : Unit => (1 : ℂˣ)) :=
  same () rfl X.blocks.length (X.grade a c hc)

def ofInduced (a : ℝˣ) (c : NNReal) (hc : 0 < c) (h : ArchimedeanProductStatement)
    (X : ComplexBlocks) : TensorGrade (constants a c hc) where
  field := .complex
  rank := X.blocks.length
  source := X.upstairs a c hc
  ground := X.downstairs a c hc
  direct := X.direct_eq a c hc
  dual := X.dual_eq a c hc
  eps := X.epsilon_eq a c hc h

theorem real_pair_rank (X Y : RealBlocks) :
    realRank (X.pair Y.dual).blocks = realRank X.blocks * realRank Y.blocks := by
  have he (x : RealBlock) : (dualRealBlock x).rank = x.rank := by cases x <;> rfl
  change realRank (realPairBlocks X.blocks (Y.blocks.map dualRealBlock)) = _
  rw [realRank_realPairBlocks]
  simp only [realRank, List.map_map, Function.comp_def, he]

theorem complex_pair_rank (X Y : ComplexBlocks) :
    (X.pair Y.dual).blocks.length = X.blocks.length * Y.blocks.length := by
  rw [ComplexBlocks.pair, length_complexPairBlocks, ComplexBlocks.dual, List.length_map]

variable (x : TensorGrade lam)

def correction := lam x.field ^ x.rank

theorem gamma_eq (s : ℂ) : x.ground.gamma s = (x.correction : ℂ) * x.source.gamma s := by
  rw [GradedFactor.gamma, GradedFactor.gamma, x.eps, Units.val_mul, x.direct, x.dual,
    mul_assoc, mul_div_assoc]
  rfl

def line (d : ℂ) : ArthurLine κ where
  roots := List.replicate x.rank (.sl x.field)
  L z t := (x.ground.L.L.denominator (t + d * z))⁻¹
  epsilon z t := (x.ground.eps.val (t + d * z) : ℂ)

def grades : List ShahidiGrade := [⟨1, by decide, x.ground.gamma⟩]

variable (d : ℂ) (hd : d ≠ 0)

theorem weyl : (x.line d).weyl lam = x.correction := by
  simp only [line, ArthurLine.weyl, List.map_replicate, List.prod_replicate]
  rfl

theorem shahidi_eq (z : ℂ) : (x.line d).shahidi lam x.grades d z =
    (x.source.step 1 1 d hd).coefficient z := by
  simp only [ArthurLine.shahidi, weyl, grades, List.map_cons, List.map_nil, List.prod_cons,
    List.prod_nil, ShahidiGrade.eval, Nat.cast_one, one_mul, mul_one, gamma_eq,
    inv_mul_cancel_left₀ (Units.ne_zero _), GradedFactor.coefficient, div_one, Units.val_one]

theorem matches_step : (x.line d).Matches lam (x.source.step 1 1 d hd) x.correction where
  weyl := by rw [weyl, show (x.source.step 1 1 d hd).lambda = 1 from rfl, mul_one]
  L₀ := by
    filter_upwards with z
    simp only [line, zero_add, x.direct]
    rfl
  L₁ := by
    filter_upwards with z
    simp only [line, x.direct]
    rfl
  eps := by
    filter_upwards with z
    simp only [line, zero_add, x.eps, GradedFactor.step, SpectralStep.atom,
      SpectralEpsilon.scale, one_mul, Units.val_mul, correction]

include hd in
theorem product_limit :
    Tendsto ((x.line d).shahidi lam x.grades d * (x.line d).scalar lam)
      (𝓝[≠] 0) (𝓝 (x.source.ratio : ℂ)) := by
  have h := (x.source.step 1 1 d hd).product_limit
  rw [GradedFactor.ratio_step] at h
  apply h.congr'
  filter_upwards [(x.matches_step d hd).scalar] with z hz
  simp only [Pi.mul_apply, x.shahidi_eq d hd, hz]

end TensorGrade
end Langlands.Endoscopy.GenericIntertwining.ArchimedeanFactors

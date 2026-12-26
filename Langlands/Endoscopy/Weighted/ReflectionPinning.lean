import Langlands.Endoscopy.Weighted.FoldedComparison
import Langlands.Endoscopy.Weighted.ReflectionBlock

/-! # Ordinary and folded pinning parameters in a reflection block -/
noncomputable section
namespace Langlands.Endoscopy.Weighted
open Matrix
open scoped MatrixGroups

namespace FoldedLift
variable {K : Type*} [Field K] {n : ℕ}

private def scaleMatrix (d : Fin n → Kˣ) : Matrix (Fin n) (Fin n) K :=
  Matrix.diagonal (fun i => (d i : K))

private theorem scale_cancel (d : Fin n → Kˣ) : scaleMatrix d * scaleMatrix d⁻¹ = 1 := by
  simp [scaleMatrix,diagonal_mul_diagonal]

/-- Change the upper-root coefficients by diagonal conjugation. The
conjugating diagonal need not have determinant one. -/
def rescale (d : Fin n → Kˣ) : SL(n,K) →* SL(n,K) where
  toFun m := ⟨scaleMatrix d * m.val * scaleMatrix d⁻¹, by
    rw [det_mul,det_mul,m.property,mul_one,← det_mul,scale_cancel,det_one]⟩
  map_one' := by apply Subtype.ext; change scaleMatrix d * 1 * scaleMatrix d⁻¹ = 1; rw [mul_one,scale_cancel]
  map_mul' a b := by
    apply Subtype.ext
    change scaleMatrix d * (a.val * b.val) * scaleMatrix d⁻¹ =
      scaleMatrix d * a.val * scaleMatrix d⁻¹ * (scaleMatrix d * b.val * scaleMatrix d⁻¹)
    have he := scale_cancel d⁻¹
    rw [inv_inv] at he
    simp only [mul_assoc]
    rw [← mul_assoc (scaleMatrix d⁻¹),he,one_mul]

theorem rescale_entry (d : Fin n → Kˣ) (m : SL(n,K)) (i j : Fin n) :
    (rescale d m).val i j = (d i : K) * m.val i j * (↑(d j)⁻¹ : K) := by
  change (scaleMatrix d * m.val * scaleMatrix d⁻¹) i j = _
  rw [scaleMatrix,scaleMatrix,mul_diagonal,diagonal_mul]
  rfl

private theorem product_val (a b : SL(n,K)) : (a * b).val = a.val * b.val := rfl

private theorem highest_val (a : Kˣ) : (highest a).val =
    !![(a : K), 0, 0; 0, 1, 0; 0, 0, (↑a⁻¹ : K)] := rfl

theorem ordinary_reflection (a : Kˣ) : rescale ![a,1] (reflection K) = diagonal a * reflection K := by
  apply Subtype.ext
  ext i j
  rw [rescale_entry,product_val]
  fin_cases i <;> fin_cases j <;> simp [diagonal,reflection,mul_apply,Fin.sum_univ_succ]

theorem folded_longest (a b : Kˣ) :
    rescale ![a*b,b,1] (longest K) = highest (a*b) * longest K := by
  apply Subtype.ext
  ext i j
  rw [rescale_entry,product_val,longest_val]
  rw [highest_val]
  fin_cases i <;> fin_cases j <;>
    simp [mul_apply,Fin.sum_univ_succ]

private theorem rescale_highest (d : Fin 3 → Kˣ) (a : Kˣ) :
    rescale d (highest a) = highest a := by
  apply Subtype.ext
  ext i j
  rw [rescale_entry,highest_val]
  fin_cases i <;> fin_cases j <;> simp [mul_comm]

variable [CharZero K]

theorem folded_reflection (a b : Kˣ) : rescale ![a*b,b,1] (pinned K (reflection K)) =
    highest (a*b / twoUnit K) * longest K := by
  rw [reflection_eq,← highest_two,map_mul,map_inv,rescale_highest,folded_longest,
    ← mul_assoc,← map_inv,← map_mul,div_eq_inv_mul]

end FoldedLift

namespace WeylCup.ReflectionBlock
open Principal FoldedLift
variable {G U V P Q D J : Type*} [Group G] [CommGroup U] [CommGroup V] [CommGroup P]
  [CommGroup Q] [Group J] {C : TorusComplex G U V} {h : G} (B : ReflectionBlock C h P)

/-- Weights on a tuple of pinning vectors. In a folded pair the projection
multiplies the two weights, even if the twist exchanges the two roots. -/
structure Weights (π : Q →* P) (D : Type*) where
  vector : Q → D
  inj : Function.Injective vector
  act : V → D → D
  twist : MulAut Q
  weight : V →* Q
  equiv : ∀ c, π (twist c) = B.θ (π c)
  root : ∀ v, π (weight v) = B.root v
  action : ∀ v c, act v (vector c) = vector (weight v * twist c)

variable {B}

theorem Weights.parameter {π : Q →* P} (w : B.Weights π D) (v : V) (c : Q)
    (hc : w.act v (w.vector c) = w.vector c) : B.root v * B.θ (π c) = π c := by
  rw [w.action] at hc
  rw [← w.root,← w.equiv,← map_mul,w.inj hc]

/-- Input to the point adjustment from the two transported words. -/
def WordParameter (B : ReflectionBlock C h P) (j : U →* J) (v : V) (n m : J) : Prop :=
  ∃ t, B.root v * B.θ t = t ∧ m = j (B.coroot t) * n

variable {K : Type*} [Field K] {I : Type*} {B₀ : ReflectionBlock C h (I → Kˣ)}
  (j : U →* J) (v : V) (n m : J)

/-- Orthogonal rank-one factors use the pinning coefficients themselves. -/
theorem ordinary (w : B₀.Weights (MonoidHom.id _) D) (c : I → Kˣ)
    (hc : w.act v (w.vector c) = w.vector c)
    (φ : (I → SL(2,K)) →* J) (hd : ∀ t, φ (fun i => FoldedLift.diagonal (t i)) = j (B₀.coroot t))
    (hn : n = φ (fun _ => reflection K))
    (hm : m = φ (fun i => rescale ![c i,1] (reflection K))) : B₀.WordParameter j v n m := by
  refine ⟨c,w.parameter v c hc,?_⟩
  rw [hn,hm,← hd,← map_mul]
  exact congrArg φ (funext fun i => ordinary_reflection (c i))

/-- The highest-root parameter of a pair of simple roots. -/
def pairProduct : ((I → Kˣ) × (I → Kˣ)) →* (I → Kˣ) :=
  (MonoidHom.fst _ _) * (MonoidHom.snd _ _)

variable [CharZero K]

/-- In the adjacent factors, divide the product of the two pinning
coefficients by two, as required by the pinned symmetric square. -/
theorem folded (w : B₀.Weights pairProduct D) (c : (I → Kˣ) × (I → Kˣ))
    (hc : w.act v (w.vector c) = w.vector c)
    (ht : B₀.θ (fun _ => twoUnit K) = (fun _ => twoUnit K))
    (φ : (I → SL(3,K)) →* J) (hd : ∀ t, φ (fun i => highest (t i)) = j (B₀.coroot t))
    (hn : n = φ (fun _ => longest K))
    (hm : m = φ (fun i => rescale ![c.1 i * c.2 i,c.2 i,1] (pinned K (reflection K)))) :
    B₀.WordParameter j v n m := by
  refine ⟨pairProduct c / (fun _ => twoUnit K),?_,?_⟩
  · rw [map_div,ht,← mul_div_assoc,w.parameter v c hc]
  · rw [hn,hm,← hd,← map_mul]
    exact congrArg φ (funext fun i => folded_reflection (c.1 i) (c.2 i))

end WeylCup.ReflectionBlock
end Langlands.Endoscopy.Weighted

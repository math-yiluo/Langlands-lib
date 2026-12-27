import Langlands.Endoscopy.Real.TemperedParameter.EvenCocycle

/-! # Uniform residual matrix conversion and the rank-zero sections -/

noncomputable section
set_option autoImplicit false

namespace Langlands.Endoscopy.Real.TemperedParameter

open Weil.Archimedean Parameter ClassicalTits GenericIntertwining ClassicalAdjoint

namespace Classical

/-- The type of the absolute root datum in the matrix conventions.
For the unitary group this is the general linear type. -/
def kind : Classical → Kind
  | .sp _ => .symplectic
  | .oddSO _ => .odd
  | .evenSO .. => .even
  | .unitary _ => .linear

/-- Number of diagonal coordinates before taking the diagram action. -/
def rank : Classical → ℕ
  | .sp n | .oddSO n | .evenSO n _ | .unitary n => n

/-- The action on the nonidentity Weil coset. Both labels at even orthogonal
rank zero denote the split trivial group. -/
def twist : Classical → Twist
  | .evenSO (_+1) η => if η then .orthogonal else .split
  | .unitary _ => .unitary
  | _ => .split

/-- Matrix coordinate of a bounded parameter of any of the four families. -/
def cocycle : (G : Classical) → G.Parameter → ResidualCocycle G.kind G.rank G.twist
  | .sp (_+1), φ => spCocycle φ
  | .oddSO (_+1), φ => oddCocycle φ
  | .evenSO (_+1) _, φ => evenCocycle φ
  | .unitary _, φ => unitaryCocycle φ
  | .sp 0, _ => trivialCocycle .symplectic
  | .oddSO 0, _ => trivialCocycle .odd
  | .evenSO 0 _, _ => trivialCocycle .even

end Classical

section RankZero

variable (k : Kind)

/-- At rank zero even the one-dimensional orthogonal dual is trivial,
by its determinant condition. -/
theorem zeroDual_eq_one (g : ClassicalAdjoint.group k 0) : g = 1 := by
  apply Subtype.ext
  apply Units.ext
  cases k with
  | symplectic =>
    let M : Matrix (Fin 1) (Fin 1) ℂ := g.val.val
    have h : M.det = 1 := (g.property (by decide)).2
    rw [Matrix.det_fin_one] at h
    change M = 1
    ext i j
    fin_cases i
    fin_cases j
    simpa using h
  | linear | odd | even =>
    ext i
    exact Fin.elim0 i

/-- For the split rank-zero groups the L-group is a direct product, and the
parameter sends `w` to `(1,w)`. -/
def zeroSection : RealWeil →* (ClassicalAdjoint.group k 0 × RealWeil) :=
  (1 : RealWeil →* ClassicalAdjoint.group k 0).prod (MonoidHom.id _)

@[simp] theorem zeroSection_proj (w : RealWeil) : (zeroSection k w).2 = w := rfl

theorem zeroSection_unique (s : RealWeil →* (ClassicalAdjoint.group k 0 × RealWeil))
    (hs : ∀ w, (s w).2 = w) : s = zeroSection k :=
  MonoidHom.ext fun w => Prod.ext (zeroDual_eq_one k (s w).1) (hs w)

/-- Interpretation of the `PUnit` parameter in the split rank-zero branches as a
homomorphic section of the actual projection. -/
def zeroSectionEquiv : PUnit.{1} ≃
    {s : RealWeil →* (ClassicalAdjoint.group k 0 × RealWeil) // ∀ w, (s w).2 = w} where
  toFun _ := ⟨zeroSection k, zeroSection_proj k⟩
  invFun _ := PUnit.unit
  left_inv _ := rfl
  right_inv s := Subtype.ext (zeroSection_unique k s.val s.property).symm

/-- The standard Weil representation of the split trivial group has degree
one for the symplectic family and zero for both special orthogonal families. -/
def zeroStandard : LRep .archimedean RealWeil (ClassicalAdjoint.size k 0) := by
  refine ⟨1, ?_, continuous_const, ?_⟩
  · intro w
    change Module.End.IsSemisimple (Matrix.toLin' (1 : Matrix (Fin (ClassicalAdjoint.size k 0))
      (Fin (ClassicalAdjoint.size k 0)) ℂ))
    rw [← Matrix.diagonal_one]
    exact BaseChange.isSemisimple_toLin'_diagonal _
  · intro i j
    refine ⟨MvPolynomial.C ((1 : Matrix (Fin (ClassicalAdjoint.size k 0))
      (Fin (ClassicalAdjoint.size k 0)) ℂ) i j), fun _ => ?_⟩
    rw [MvPolynomial.eval_C]
    rfl

theorem zeroStandard_eq (w : RealWeil) : (zeroStandard k).val w = (zeroSection k w).1.val := rfl

theorem zeroSection_matrix (w : RealWeil) :
    (zeroSection k w).1.val = (trivialCocycle k).toFun w := rfl

theorem zeroStandard_tempered : TemperedL (zeroStandard k) := (trivialCocycle k).bounded

end RankZero

end Langlands.Endoscopy.Real.TemperedParameter

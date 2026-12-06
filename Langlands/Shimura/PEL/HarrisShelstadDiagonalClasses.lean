import Langlands.Shimura.PEL.HarrisShelstadCartanReduction
import Langlands.Shimura.PEL.HarrisShelstadEllipticDiagonalization

/-! # Permutations of diagonal entries in elliptic Harris stable classes -/

noncomputable section

open Algebra NumberField
open scoped Classical

set_option autoImplicit false
set_option quotPrecheck false

namespace Langlands.Shimura.KottwitzReal

open private diagonalParameters diagonalPoint diagonalPoint_matrix diagonalPoint_multiplier
  continuous_diagonalPoint isStablyConjugate_of_matrices charpoly_roots_diagonal
  from Langlands.Shimura.PEL.HarrisShelstadCartanReduction

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "σ" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ ℝ
local notation "I" => (E →+* ℝ)
local notation "M" => Matrix (Fin n) (Fin n) ℂ

/-- The diagonal Harris point obtained by permuting the entries separately
at each real place. -/
def harrisPermutedDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (p : I → Equiv.Perm (Fin n)) : G :=
  diagonalPoint D C c (fun τ i => d τ (p τ i)) (fun τ i => hd τ (p τ i))

theorem pointMatrices_harrisPermutedDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (p : I → Equiv.Perm (Fin n)) (τ : I) :
    pointMatrices D C (harrisPermutedDiagonalPoint D C c d hd p) τ =
      Matrix.diagonal (d τ ∘ p τ) :=
  diagonalPoint_matrix D C _ _ _ τ

theorem multiplier_harrisPermutedDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (p : I → Equiv.Perm (Fin n)) :
    multiplier σ (harrisPermutedDiagonalPoint D C c d hd p) = c :=
  diagonalPoint_multiplier D C _ _ _

theorem continuous_harrisPermutedDiagonalPoint (c : ℝˣ) (p : I → Equiv.Perm (Fin n)) :
    Continuous (fun d : {d : I → Fin n → ℂ // ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)} =>
      harrisPermutedDiagonalPoint D C c d.val d.property p) := by
  let permute : diagonalParameters (E := E) (n := n) c →
      diagonalParameters (E := E) (n := n) c :=
    fun d => ⟨fun τ i => d.val τ (p τ i), fun τ i => d.property τ (p τ i)⟩
  have h : Continuous (fun d : diagonalParameters (E := E) (n := n) c =>
      fun τ i => d.val τ (p τ i)) :=
    continuous_pi fun τ => continuous_pi fun i =>
      (continuous_apply (p τ i)).comp ((continuous_apply τ).comp continuous_subtype_val)
  have hp : Continuous permute := h.subtype_mk _
  change Continuous ((fun d : diagonalParameters (E := E) (n := n) c =>
    diagonalPoint D C c d.val d.property) ∘ permute)
  exact (continuous_diagonalPoint D C c).comp hp

theorem isStablyConjugate_harrisPermutedDiagonalPoint (c : ℝˣ) (d : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ)) (p : I → Equiv.Perm (Fin n))
    {γ : G} (hν : multiplier σ γ = c)
    (hγ : ∀ τ, pointMatrices D C γ τ = Matrix.diagonal (d τ)) :
    IsStablyConjugate D γ (harrisPermutedDiagonalPoint D C c d hd p) := by
  refine isStablyConjugate_of_matrices D C
    (hν.trans (multiplier_harrisPermutedDiagonalPoint D C c d hd p).symm) ?_
  intro τ
  let U : Mˣ := (Matrix.permMatrixHom (n := Fin n) (R := ℂ)).toHomUnits (p τ)⁻¹
  refine ⟨U, ?_⟩
  rw [hγ τ, pointMatrices_harrisPermutedDiagonalPoint]
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  change Equiv.Perm.permMatrix ℂ ((p τ)⁻¹)⁻¹ i j * d τ j =
    d τ (p τ i) * Equiv.Perm.permMatrix ℂ ((p τ)⁻¹)⁻¹ i j
  simp only [inv_inv, Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Equiv.toPEquiv_apply,
    Option.mem_def, Option.some.injEq]
  split
  · rename_i hij
    rw [one_mul, mul_one, hij]
  · rw [zero_mul, mul_zero]

/-- Every ordinary class of a diagonal elliptic semisimple stable class
contains a point obtained by permuting the diagonal entries. -/
theorem isStablyConjugate_iff_exists_isConj_harrisPermutedDiagonalPoint
    (c : ℝˣ) (d : I → Fin n → ℂ) (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ))
    {γ : G} (hss : IsSemisimple D C γ) (hell : IsElliptic D C γ)
    (hν : multiplier σ γ = c) (hγ : ∀ τ, pointMatrices D C γ τ = Matrix.diagonal (d τ))
    (δ : G) :
    IsStablyConjugate D γ δ ↔ ∃ p : I → Equiv.Perm (Fin n),
      IsConj δ (harrisPermutedDiagonalPoint D C c d hd p) := by
  constructor
  · intro hs
    obtain ⟨q, _, e, he⟩ := harrisMultiplierOneEllipticDiagonalization D C δ
      (isSemisimple_of_isStablyConjugate D C hs hss)
      ((isElliptic_iff_of_isStablyConjugate D C hs).mp hell)
    have hq : IsConj δ (q⁻¹ * δ * q) := isConj_iff.mpr ⟨q⁻¹, by rw [inv_inv]⟩
    have hp (τ : I) : ∃ p : Equiv.Perm (Fin n), ∀ i, e τ i = d τ (p i) := by
      have hpoly := charpoly_eq_of_isStablyConjugate D C
        (hs.trans (isStablyConjugate_of_isConj D hq)) τ
      rw [hγ τ, he τ] at hpoly
      have hroots := congrArg Polynomial.roots hpoly.symm
      rw [charpoly_roots_diagonal, charpoly_roots_diagonal] at hroots
      exact Langlands.Combinatorics.exists_equiv_of_ofFn_multiset_eq _ _ hroots
    choose p hp using hp
    refine ⟨p, ?_⟩
    convert hq using 1
    apply pointMatrices_injective D C
    funext τ
    rw [pointMatrices_harrisPermutedDiagonalPoint, he τ]
    exact congrArg Matrix.diagonal (funext fun i => (hp τ i).symm)
  · rintro ⟨p, hp⟩
    exact (isStablyConjugate_harrisPermutedDiagonalPoint D C c d hd p hν hγ).trans
      (isStablyConjugate_of_isConj D hp.symm)

/-- A conjugator between two permutations of injective tuples also
intertwines the same permutations of any other tuples. -/
theorem isConj_harrisPermutedDiagonalPoint_of_injective
    (c b : ℝˣ) (d e : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ))
    (he : ∀ τ i, Complex.normSq (e τ i) = (b : ℝ))
    (p q : I → Equiv.Perm (Fin n)) (hinj : ∀ τ, Function.Injective (d τ))
    (h : IsConj (harrisPermutedDiagonalPoint D C c d hd p)
      (harrisPermutedDiagonalPoint D C c d hd q)) :
    IsConj (harrisPermutedDiagonalPoint D C b e he p)
      (harrisPermutedDiagonalPoint D C b e he q) := by
  obtain ⟨x, hx⟩ := isConj_iff.mp h
  refine isConj_iff.mpr ⟨x, mul_inv_eq_iff_eq_mul.mpr ?_⟩
  apply pointMatrices_injective D C
  funext τ
  have hτ := congrArg (fun γ : G => pointMatrices D C γ τ) (mul_inv_eq_iff_eq_mul.mp hx)
  simp only [pointMatrices_mul_apply, pointMatrices_harrisPermutedDiagonalPoint] at hτ ⊢
  ext i j
  rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
  by_cases hzero : pointMatrices D C x τ i j = 0
  · rw [hzero, zero_mul, mul_zero]
  · have hentry := congrArg (fun m : M => m i j) hτ
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    change pointMatrices D C x τ i j * d τ (p τ j) =
      d τ (q τ i) * pointMatrices D C x τ i j at hentry
    rw [mul_comm (d τ (q τ i))] at hentry
    have hij := hinj τ (mul_left_cancel₀ hzero hentry)
    change pointMatrices D C x τ i j * e τ (p τ j) =
      e τ (q τ i) * pointMatrices D C x τ i j
    rw [hij, mul_comm]

/-- Permuted diagonals exhaust every elliptic semisimple stable class with
a diagonal anchor. Their ordinary class relation is constant on injective
tuples. -/
def HarrisPermutedDiagonalClassesStatement : Prop :=
  (∀ (c : ℝˣ) (d : I → Fin n → ℂ) (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ))
    (γ : G), IsSemisimple D C γ → IsElliptic D C γ → multiplier σ γ = c →
    (∀ τ, pointMatrices D C γ τ = Matrix.diagonal (d τ)) →
    ∀ δ : G, IsStablyConjugate D γ δ ↔
      ∃ p : I → Equiv.Perm (Fin n), IsConj δ (harrisPermutedDiagonalPoint D C c d hd p)) ∧
  (∀ (c b : ℝˣ) (d e : I → Fin n → ℂ)
    (hd : ∀ τ i, Complex.normSq (d τ i) = (c : ℝ))
    (he : ∀ τ i, Complex.normSq (e τ i) = (b : ℝ))
    (p q : I → Equiv.Perm (Fin n)),
    (∀ τ, Function.Injective (d τ)) → (∀ τ, Function.Injective (e τ)) →
    (IsConj (harrisPermutedDiagonalPoint D C c d hd p)
      (harrisPermutedDiagonalPoint D C c d hd q) ↔
      IsConj (harrisPermutedDiagonalPoint D C b e he p)
        (harrisPermutedDiagonalPoint D C b e he q)))

theorem harrisPermutedDiagonalClasses : HarrisPermutedDiagonalClassesStatement D C := by
  refine ⟨fun c d hd γ => isStablyConjugate_iff_exists_isConj_harrisPermutedDiagonalPoint
    D C c d hd (γ := γ), fun c b d e hd he p q hd' he' => ?_⟩
  exact ⟨isConj_harrisPermutedDiagonalPoint_of_injective D C c b d e hd he p q hd',
    isConj_harrisPermutedDiagonalPoint_of_injective D C b c e d he hd p q he'⟩

end Langlands.Shimura.KottwitzReal

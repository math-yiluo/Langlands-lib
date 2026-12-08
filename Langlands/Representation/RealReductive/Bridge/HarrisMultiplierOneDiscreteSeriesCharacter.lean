import Langlands.Representation.RealReductive.Bridge.HarrisMultiplierOneDiscreteSeriesCharacterStatement
import Langlands.Shimura.PEL.HarrisEllipticCharacterWeylReduction
import Langlands.Shimura.PEL.HarrisUnitaryBlockInfinitesimalCharacter

/-! # From Harish-Chandra's formula to the multiplier-one Weyl character input

`HarrisMultiplierOneDiscreteSeriesCharacterStatement` implies
`HarrisMultiplierOneWeylCharacterStatement`. -/

noncomputable section

open Algebra NumberField Module MeasureTheory MeasureTheory.Measure
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinearProduct
open scoped Classical TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.RealReductive.Bridge

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.Shimura Langlands.Shimura.KottwitzReal

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w a h

section Combinatorics

/-- A strictly antitone permutation of `Fin n` is the reversal. -/
private theorem eq_revPerm_of_strictAnti {n : ℕ} (s : Equiv.Perm (Fin n)) (hs : StrictAnti s) :
    s = Fin.revPerm := by
  have h1 : StrictMono (Fin.rev ∘ s) := Fin.rev_strictAnti.comp hs
  have h2 : (Fin.rev ∘ s) = _root_.id := by
    refine (h1.range_inj_of_wellFoundedLT strictMono_id).mp ?_
    rw [Set.range_id]
    exact (Fin.rev_involutive.surjective.comp s.surjective).range_eq
  ext p
  have hp := congrFun h2 p
  simp only [Function.comp_apply, _root_.id] at hp
  have hsp : s p = p.rev := by rw [← Fin.rev_rev (s p), hp]
  rw [hsp]
  rfl

/-- Strict monotonicity on `Fin n` from adjacent indices. -/
private theorem strictMono_of_adjacent {n : ℕ} (t : Fin n → ℤ)
    (h : ∀ p q : Fin n, q.val = p.val + 1 → t p < t q) : StrictMono t := by
  cases n with
  | zero => exact fun p => p.elim0
  | succ m => exact Fin.strictMono_iff_lt_succ.mpr fun i => h _ _ (by simp)

/-- The Vandermonde determinant at inverses, multiplied by `∏ x_i^(n-1)`, is the
determinant at `x` with reversed columns. -/
private theorem det_projVandermonde_inv {n : ℕ} (x : Fin n → ℂ) (hx : ∀ i, x i ≠ 0) :
    (Matrix.projVandermonde (fun _ => 1) (fun i => (x i)⁻¹)).det * ∏ i, x i ^ (n - 1) =
      ((Equiv.Perm.sign (Fin.revPerm : Equiv.Perm (Fin n)) : ℤ) : ℂ) *
        (Matrix.projVandermonde (fun _ => (1 : ℂ)) x).det := by
  have hM : Matrix.projVandermonde (fun _ => (1 : ℂ)) (fun i => (x i)⁻¹) =
      Matrix.of fun i j => (x i ^ (n - 1))⁻¹ *
        ((Matrix.projVandermonde (fun _ => (1 : ℂ)) x).submatrix id Fin.revPerm) i j := by
    ext i j
    simp only [Matrix.projVandermonde_apply, one_pow, one_mul, Matrix.of_apply,
      Matrix.submatrix_apply, _root_.id]
    change (x i)⁻¹ ^ j.rev.val = (x i ^ (n - 1))⁻¹ * x i ^ (j.rev.rev.val)
    rw [Fin.rev_rev, inv_pow]
    have hj : n - 1 = j.val + j.rev.val := by rw [Fin.val_rev]; omega
    rw [hj, pow_add, mul_inv, mul_comm (x i ^ j.val)⁻¹, mul_assoc,
      inv_mul_cancel₀ (pow_ne_zero _ (hx i)), mul_one]
  have hne : ∏ i, x i ^ (n - 1) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx i)
  rw [hM, Matrix.det_mul_column, Matrix.det_permute', Finset.prod_inv_distrib, mul_comm,
    ← mul_assoc, mul_inv_cancel₀ hne, one_mul]

/-- If every simple root of a base of the diagonal root datum is adjacent, then every
adjacent root `e_p - e_{p+1}` is simple. -/
private theorem adjacent_mem_support {n m : ℕ} (B : (diagonalRootDatum n (Fin m) ℂ).Base)
    (hB : ∀ a : DiagonalRootIndex n (Fin m), a ∈ B.support →
      a.2.val.2.val = a.2.val.1.val + 1)
    (a : DiagonalRootIndex n (Fin m)) (ha : a.2.val.2.val = a.2.val.1.val + 1) :
    a ∈ B.support := by
  by_contra hna
  let g : Option (Fin m × Fin n) → ℤ := fun c => c.elim 0 fun q =>
    if q.1 = a.1 ∧ q.2.val ≤ a.2.val.1.val then 1 else 0
  let ν := (splitTorus.cocharacterLatticeEquiv ℂ (Option (Fin m × Fin n))).symm g
  let f := ((diagonalRootDatum n (Fin m) ℂ).toLinearMap.flip ν).toAddMonoidHom
  have hroot (b : DiagonalRootIndex n (Fin m)) : f ((diagonalRootDatum n (Fin m) ℂ).root b) =
      g (some (b.1, b.2.val.1)) - g (some (b.1, b.2.val.2)) := by
    change (diagonalRootDatum n (Fin m) ℂ).root' b ν = _
    rw [diagonalRootDatum_root', AddEquiv.apply_symm_apply]
  have hzero : ∀ x ∈ AddSubmonoid.closure
      ((diagonalRootDatum n (Fin m) ℂ).root '' (B.support : Set (DiagonalRootIndex n (Fin m)))),
      f x = 0 := by
    intro x hx
    induction hx using AddSubmonoid.closure_induction with
    | mem x hx =>
      obtain ⟨b, hb, rfl⟩ := hx
      have hb' := hB b hb
      rw [hroot]
      simp only [g, Option.elim_some]
      by_cases h1 : b.1 = a.1
      · by_cases h2 : b.2.val.1.val = a.2.val.1.val
        · exfalso
          apply hna
          have hba : b = a := by
            obtain ⟨b1, ⟨⟨b2, b3⟩, hb23⟩⟩ := b
            obtain ⟨a1, ⟨⟨a2, a3⟩, ha23⟩⟩ := a
            simp only at h1 h2 hb' ha
            subst h1
            have e2 : b2 = a2 := Fin.ext h2
            have e3 : b3 = a3 := Fin.ext (by omega)
            subst e2
            subst e3
            rfl
          rw [← hba]
          exact hb
        · simp only [h1, true_and]
          split_ifs <;> omega
      · simp [h1]
    | zero => simp
    | add x y _ _ hx hy => rw [map_add, hx, hy, add_zero]
  have hone : f ((diagonalRootDatum n (Fin m) ℂ).root a) = 1 := by
    have h1 : g (some (a.1, a.2.val.1)) = 1 := by simp [g]
    have h2 : g (some (a.1, a.2.val.2)) = 0 := by
      simp [g]
      omega
    rw [hroot, h1, h2]
    norm_num
  rcases B.root_mem_or_neg_mem a with h | h
  · have h' := hzero _ h
    rw [hone] at h'
    exact one_ne_zero h'
  · have h' := hzero _ h
    rw [map_neg, hone] at h'
    norm_num at h'

end Combinatorics

section Alternants

variable {I : Type*} [Fintype I] {n : ℕ} (dist : I) (hn : 0 < n)

/-- The signed signature alternant of `∏ y_{τ, e_τ⁻¹ i} ^ ℓ_{τ, i}` at the inverses of
`x`, divided by the Weyl denominator there, is the inverse Weyl quotient at `x` of the
monomial with exponents `-ℓ ∘ s + (n - 1)`, for the block reversal `s`, with Weyl
parameter `s⁻¹ e`. -/
private theorem inverse_alternant_eq (x : I → Fin n → ℂ) (hx : ∀ τ i, x τ i ≠ 0)
    (e s : I → Equiv.Perm (Fin n)) (hrev : ∀ τ, s τ = Fin.revPerm)
    (ℓ wt : I → Fin n → ℤ) (hw : ∀ τ j, wt τ j = -ℓ τ (s τ j) + ((n - 1 : ℕ) : ℤ)) :
    (-1 : ℂ) ^ (n - 1) * harrisWeylSign ℂ e *
        (harrisSignatureWeylAlternant dist hn
            (fun y => ∏ τ, ∏ i, y τ ((e τ).symm i) ^ ℓ τ i) (fun τ i => (x τ i)⁻¹) /
          harrisWeylDenominator (fun τ i => (x τ i)⁻¹)) =
      harrisInverseWeylQuotient dist hn (fun y => ∏ τ, ∏ j, y τ j ^ wt τ j)
        (fun τ => (s τ)⁻¹ * e τ) x := by
  have hP0 : (∏ τ, ∏ i, x τ i ^ (n - 1)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun τ _ =>
      Finset.prod_ne_zero_iff.mpr fun i _ => pow_ne_zero _ (hx τ i)
  have hden : harrisWeylDenominator (fun τ i => (x τ i)⁻¹) * ∏ τ, ∏ i, x τ i ^ (n - 1) =
      harrisWeylSign ℂ s * harrisWeylDenominator x := by
    simp only [harrisWeylDenominator, harrisWeylSign, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun τ _ => ?_
    rw [hrev τ]
    exact det_projVandermonde_inv (x τ) (hx τ)
  have hnum : harrisSignatureWeylAlternant dist hn
        (fun y => ∏ τ, ∏ i, y τ ((e τ).symm i) ^ ℓ τ i) (fun τ i => (x τ i)⁻¹) *
          ∏ τ, ∏ i, x τ i ^ (n - 1) =
      harrisSignatureWeylAlternant dist hn
        (fun y => ∏ τ, ∏ j, y τ (((s τ)⁻¹ * e τ).symm j) ^ wt τ j) x := by
    simp only [harrisSignatureWeylAlternant, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [mul_assoc, ← Finset.prod_mul_distrib]
    congr 1
    refine Finset.prod_congr rfl fun τ _ => ?_
    have e1 : ∏ i, (x τ ((k.val τ).symm ((e τ).symm i)))⁻¹ ^ ℓ τ i =
        ∏ j, (x τ ((k.val τ).symm ((e τ).symm (s τ j))))⁻¹ ^ ℓ τ (s τ j) :=
      (Fintype.prod_equiv (s τ) _ _ fun j => rfl).symm
    have e2 : ∏ i, x τ i ^ (n - 1) =
        ∏ j, x τ ((k.val τ).symm ((e τ).symm (s τ j))) ^ (n - 1) :=
      (Fintype.prod_equiv ((s τ).trans ((e τ).symm.trans (k.val τ).symm)) _ _
        fun j => rfl).symm
    rw [e1, e2, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun j _ => ?_
    have hperm : ((s τ)⁻¹ * e τ).symm j = (e τ).symm (s τ j) := rfl
    rw [hperm, hw, zpow_add₀ (hx τ _), zpow_neg, zpow_natCast, inv_zpow]
  have hsign : harrisWeylSign ℂ (fun τ => (s τ)⁻¹ * e τ) =
      harrisWeylSign ℂ s * harrisWeylSign ℂ e := by
    simp only [harrisWeylSign, Equiv.Perm.sign_mul, Equiv.Perm.sign_inv, Units.val_mul,
      Int.cast_mul, Finset.prod_mul_distrib]
  have hinv : (harrisWeylSign ℂ s)⁻¹ = harrisWeylSign ℂ s :=
    inv_eq_of_mul_eq_one_right (harrisWeylSign_mul_self s)
  rw [harrisInverseWeylQuotient, hsign, ← mul_div_mul_right _ _ hP0, hnum, hden,
    mul_comm (harrisWeylSign ℂ s), div_mul_eq_div_div, div_eq_mul_inv _ (harrisWeylSign ℂ s),
    hinv]
  ring

end Alternants

section Bridge

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)
  {L : Type} [Field L] [Algebra ℚ L] [Algebra L ℂ]
  {V₀ : Type a} [AddCommGroup V₀] [Module L V₀]
  (ρ : (D.rationalInvolution.baseChange L).AlgebraicRepresentation V₀)

local notation "I" => (E →+* ℝ)
local notation "J" => Fin (Nat.card I)
local notation "χcoords" => splitTorus.characterLatticeEquiv ℂ (Option (J × Fin n))

/-- Harish-Chandra's formula on the multiplier-one group gives the inverse Weyl
character input of the regular elliptic Harris character sum. -/
theorem harrisMultiplierOneWeylCharacter_of_general
    (hgen : HarrisMultiplierOneDiscreteSeriesCharacterStatement.{u,v,w,h} D C) :
    HarrisMultiplierOneWeylCharacterStatement.{u,v,w,a,h} D C ρ := by
  intro hρ χ hχρ μ hμ P hP m b place B lam hB hhw S hK hL hirr R₀
  obtain ⟨Ψ, e, ℓ, hℓ, hs, hreg, hval⟩ := hgen χ μ hμ P hP.1 hP.2.1 S hK hL hirr
    (fun τ p => -((χcoords lam (some (place τ, p)) : ℤ) : ℂ))
    (fun τ k => harrisUnitaryBlockInfinitesimalCharacter D C ρ P S hL b place hP.2.2 B lam
      hB hhw τ ⟨VermaCentral.gel n k, VermaCentral.gel_mem_center n k⟩)
  choose s hs using hs
  have hsℤ : ∀ τ p, ℓ τ (s τ p) = -χcoords lam (some (place τ, p)) + p.val := by
    intro τ p
    exact_mod_cast hs τ p
  have hdom : ∀ (τ : I) (p q : Fin n), q.val = p.val + 1 →
      χcoords lam (some (place τ, q)) ≤ χcoords lam (some (place τ, p)) := by
    intro τ p q hpq
    have hne : p ≠ q := fun hpq' => by rw [hpq'] at hpq; omega
    let a : DiagonalRootIndex n J := (place τ, ⟨(p, q), hne⟩)
    have ha := adjacent_mem_support B hB a hpq
    have hd := hhw.isDominantWeight ⟨a, ha⟩
    change 0 ≤ (diagonalRootDatum n J ℂ).coroot' a lam at hd
    rw [diagonalRootDatum_coroot'] at hd
    simp only [a] at hd
    omega
  have hrev : ∀ τ, s τ = Fin.revPerm := by
    intro τ
    apply eq_revPerm_of_strictAnti
    have hmono : StrictMono (fun p : Fin n => ℓ τ (s τ p)) := by
      apply strictMono_of_adjacent
      intro p q hpq
      rw [hsℤ, hsℤ]
      have := hdom τ p q hpq
      omega
    intro p q hpq
    exact lt_of_not_ge fun hle => absurd ((hℓ τ).antitone hle) (not_le.mpr (hmono hpq))
  refine ⟨Ψ, fun τ => (s τ)⁻¹ * e τ, hreg, ?_⟩
  intro g d hd hg
  have hginv : ∀ τ, pointMatrices D C (g⁻¹).val τ =
      Matrix.diagonal (fun i => (((d τ i)⁻¹ : ℂˣ) : ℂ)) := by
    intro τ
    have h1 := pointMatrices_inv_mul D C g.val τ
    rw [hg τ] at h1
    have h2 : Matrix.diagonal (fun i => (d τ i : ℂ)) *
        Matrix.diagonal (fun i => (((d τ i)⁻¹ : ℂˣ) : ℂ)) = 1 := by
      rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
      congr 1
      funext i
      simp
    calc pointMatrices D C (g⁻¹).val τ
        = pointMatrices D C (g.val)⁻¹ τ * (Matrix.diagonal (fun i => (d τ i : ℂ)) *
            Matrix.diagonal (fun i => (((d τ i)⁻¹ : ℂˣ) : ℂ))) := by
          rw [h2, mul_one]
          rfl
      _ = _ := by rw [← mul_assoc, h1, one_mul]
  rw [hval g⁻¹ (fun τ i => (d τ i)⁻¹) (fun τ => inv_injective.comp (hd τ)) hginv]
  simp only [Units.val_inv_eq_inv_val]
  let _ : Fintype (E →+* ℝ) := Fintype.ofFinite _
  let wt : I → Fin n → ℤ := fun τ j =>
    χcoords (lam + diagonalWeylShift n J ℂ) (some (place τ, j))
  have hw : ∀ τ j, wt τ j = -ℓ τ (s τ j) + ((n - 1 : ℕ) : ℤ) := by
    intro τ j
    rw [hsℤ]
    simp only [wt, map_add, diagonalWeylShift, AddEquiv.apply_symm_apply, Pi.add_apply,
      Option.elim_some, Fin.val_rev]
    have := j.isLt
    omega
  have hmon : harrisShiftedCoefficientMonomial place lam =
      fun y => ∏ τ, ∏ j, y τ j ^ wt τ j := rfl
  rw [hmon]
  exact inverse_alternant_eq C.distinguished _ (fun τ i => (d τ i : ℂ))
    (fun τ i => (d τ i).ne_zero) e s hrev ℓ wt hw

/-- Harish-Chandra's formula on the multiplier-one group implies the inverse Weyl
character input `HarrisMultiplierOneWeylCharacterStatement`. -/
abbrev HarrisMultiplierOneWeylCharacterBridgeStatement : Prop :=
  HarrisMultiplierOneDiscreteSeriesCharacterStatement.{u,v,w,h} D C →
    HarrisMultiplierOneWeylCharacterStatement.{u,v,w,a,h} D C ρ

theorem harrisMultiplierOneWeylCharacterBridge :
    HarrisMultiplierOneWeylCharacterBridgeStatement.{u,v,w,a,h} D C ρ :=
  harrisMultiplierOneWeylCharacter_of_general D C ρ

/-- Harish-Chandra's formula on the multiplier-one group implies the regular elliptic
character sum `HarrisRegularEllipticCharacterSumStatement`, through
`harrisEllipticCharacterWeylReduction`. -/
theorem harrisRegularEllipticCharacterSum_of_general [FiniteDimensional L V₀]
    (hgen : HarrisMultiplierOneDiscreteSeriesCharacterStatement.{u,v,w,h} D C) :
    HarrisRegularEllipticCharacterSumStatement.{u,v,w,a,h} D C ρ :=
  harrisEllipticCharacterWeylReduction D C ρ
    (harrisMultiplierOneWeylCharacter_of_general D C ρ hgen)

end Bridge

end Langlands.RealReductive.Bridge

import Langlands.Shimura.Unitary.KottwitzMinusculeSupport
import Langlands.Shimura.Unitary.KottwitzIwasawaDescent

/-! # Diagonal exponents of upper triangular similitude points -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {S : Type uS} [Field S] [Algebra ℚ S]
variable (C : GeometricChart c θ) (e : S →ₐ[ℚ] PadicAlgCl p)

local notation "G" => σ.rationalInvolution.Points S
local notation "μ" => AlgebraInvolution.Points.multiplier σ.rationalInvolution S
local notation "J" => integralLevel C e

private theorem matrix_diag_mul {F : Type*} [Field F] {M N : Matrix (Fin n) (Fin n) F}
    (hM : M.IsUpperTriangular) (hN : N.IsUpperTriangular) (k : Fin n) :
    (M * N) k k = M k k * N k k := by
  rw [Matrix.mul_apply, Fintype.sum_eq_single k]
  intro j hj
  rcases lt_or_gt_of_ne hj with h | h
  · rw [hM h, zero_mul]
  · rw [hN h, mul_zero]

/-- The upper triangular subgroup in the geometric chart. -/
def upperTriangularPoints : Subgroup G where
  carrier := {g | ∀ i, (pointMatrices C e g i).IsUpperTriangular}
  one_mem' := fun i => by rw [pointMatrices_one]; exact Matrix.blockTriangular_one
  mul_mem' := fun {g h} hg hh i => by rw [pointMatrices_mul]; exact (hg i).mul (hh i)
  inv_mem' := fun {g} hg i => by
    let : Invertible (pointMatrices C e g i) :=
      ⟨pointMatrices C e g⁻¹ i, pointMatrices_inv_mul C e g i, pointMatrices_mul_inv C e g i⟩
    rw [← Matrix.inv_eq_left_inv (pointMatrices_inv_mul C e g i)]
    exact Matrix.blockTriangular_inv_of_blockTriangular (hg i)

theorem pointMatrices_diag_mul {g h : G}
    (hg : g ∈ upperTriangularPoints C e) (hh : h ∈ upperTriangularPoints C e)
    (i : K →+* ℂ) (k : Fin n) :
    pointMatrices C e (g * h) i k k = pointMatrices C e g i k k * pointMatrices C e h i k k := by
  rw [pointMatrices_mul, matrix_diag_mul (hg i) (hh i)]

private theorem pointMatrices_diag_mul_inverse {g : G} (hg : g ∈ upperTriangularPoints C e)
    (i : K →+* ℂ) (k : Fin n) :
    pointMatrices C e g i k k * pointMatrices C e g⁻¹ i k k = 1 := by
  rw [← pointMatrices_diag_mul C e hg (inv_mem hg), mul_inv_cancel, pointMatrices_one,
    Matrix.one_apply_eq]

theorem pointMatrices_diag_ne_zero {g : G} (hg : g ∈ upperTriangularPoints C e)
    (i : K →+* ℂ) (k : Fin n) : pointMatrices C e g i k k ≠ 0 := by
  intro h
  have he := pointMatrices_diag_mul_inverse C e hg i k
  rw [h, zero_mul] at he
  exact zero_ne_one he

theorem pointMatrices_diag_inv {g : G} (hg : g ∈ upperTriangularPoints C e)
    (i : K →+* ℂ) (k : Fin n) :
    pointMatrices C e g⁻¹ i k k = (pointMatrices C e g i k k)⁻¹ := by
  apply (mul_left_cancel₀ (pointMatrices_diag_ne_zero C e hg i k))
  rw [pointMatrices_diag_mul_inverse C e hg, mul_inv_cancel₀ (pointMatrices_diag_ne_zero C e hg _ _)]

/-- The similitude law on a diagonal entry of an upper triangular point. -/
theorem pointMatrices_diag_mul_conjugate (hn : 0 < n) {g : G}
    (hg : g ∈ upperTriangularPoints C e) (i : K →+* ℂ) (k : Fin n) :
    pointMatrices C e g i k k * pointMatrices C e g (ComplexEmbedding.conjugate i) k.rev k.rev =
      e (μ g : S) := by
  let x : S ⊗[ℚ] A := g.1.1
  let y := σ.rationalInvolution.baseChange S x
  have h : x * y = algebraMap S (S ⊗[ℚ] A) (μ g : S) :=
    ((σ.rationalInvolution.baseChange S).mem_similitudes_iff g.1).mp g.2
  have hx : (C.coordinatesOver e x i).IsUpperTriangular := hg i
  have hy : (C.coordinatesOver e y i).IsUpperTriangular := by
    intro a b hab
    rw [GeometricChart.coordinatesOver_involution C e hn]
    exact hg _ (Fin.rev_lt_rev.mpr hab)
  have he := congrArg (fun z => C.coordinatesOver e z i k k) h
  change (C.coordinatesOver e (x * y) i k k : PadicAlgCl p) = _ at he
  rw [map_mul, Pi.mul_apply, matrix_diag_mul hx hy,
    GeometricChart.coordinatesOver_scalar, Matrix.diagonal_apply_eq] at he
  rw [GeometricChart.coordinatesOver_involution C e hn] at he
  exact he

variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)

/-- The upper triangular representative `t * u` has the prescribed powers of `p`
on its diagonal. -/
theorem cocharacter_mul_upper_diagonal {a : Cocharacter E n} {t u : G}
    (ht : IsCocharacterPoint hΦ C e a t) (hu : IsUpperUnipotent C e u) :
    t * u ∈ upperTriangularPoints C e ∧
      ∀ i k, pointMatrices C e (t * u) i k k =
        (p : PadicAlgCl p) ^ labelledExponent hΦ a i k := by
  have ht' : t ∈ upperTriangularPoints C e := by
    intro i
    rw [cocharacterPoint_coordinates hΦ C e ht]
    exact Matrix.blockTriangular_diagonal _
  have hu' : u ∈ upperTriangularPoints C e := fun i _ _ hk => hu.2.2 i _ _ hk
  refine ⟨mul_mem ht' hu', fun i k => ?_⟩
  rw [pointMatrices_diag_mul C e ht' hu', hu.2.1, mul_one,
    cocharacterPoint_coordinates hΦ C e ht, Matrix.diagonal_apply_eq]

/-- The Iwasawa exponent is unique whenever it exists. -/
theorem isIwasawaExponent_unique (hn : 0 < n) {q : G ⧸ J} {a b : Cocharacter E n}
    (ha : IsIwasawaExponent hΦ C e J q a) (hb : IsIwasawaExponent hΦ C e J q b) : a = b := by
  obtain ⟨ta, ua, hta, hua, hqa⟩ := ha
  obtain ⟨tb, ub, htb, hub, hqb⟩ := hb
  obtain ⟨ha, had⟩ := cocharacter_mul_upper_diagonal C e hΦ hta hua
  obtain ⟨hb, hbd⟩ := cocharacter_mul_upper_diagonal C e hΦ htb hub
  let x := ta * ua
  let y := tb * ub
  have hJ : x⁻¹ * y ∈ J := QuotientGroup.eq.mp (hqa.symm.trans hqb)
  have hJ' : y⁻¹ * x ∈ J := by simpa [mul_inv_rev] using ((integralLevel C e).inv_mem hJ)
  have hp : (p : PadicAlgCl p) ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hdiag : ∀ i k, labelledExponent hΦ a i k = labelledExponent hΦ b i k := by
    intro i k
    have h₁ := (mem_integralLevel_iff C e _).mp hJ |>.1 i k k
    have h₂ := (mem_integralLevel_iff C e _).mp hJ' |>.1 i k k
    rw [pointMatrices_diag_mul C e (inv_mem ha) hb, pointMatrices_diag_inv C e ha, had, hbd,
      ← zpow_neg, ← zpow_add₀ hp, geomPrime_zpow_mem_iff] at h₁
    rw [pointMatrices_diag_mul C e (inv_mem hb) ha, pointMatrices_diag_inv C e hb, hbd, had,
      ← zpow_neg, ← zpow_add₀ hp, geomPrime_zpow_mem_iff] at h₂
    omega
  have hext (z : (E →+* ℝ) × Bool) (k : Fin n) : cocharExtend a z k = cocharExtend b z k := by
    simpa only [labelledExponent, Equiv.symm_apply_apply] using hdiag (cmFactorEmbeddingEquiv Φ hΦ z) k
  have h₂ : a.2 = b.2 := by
    funext τ k
    simpa [cocharExtend] using hext (τ, true) k
  let i : K →+* ℂ := Classical.choice (inferInstance : Nonempty (K →+* ℂ))
  let τ := ((cmFactorEmbeddingEquiv Φ hΦ).symm i).1
  have h₁ := hext (τ, false) ⟨0, hn⟩
  simp only [cocharExtend, Bool.false_eq_true, ↓reduceIte, h₂] at h₁
  exact Prod.ext (by omega) h₂

section Normalization

variable [Algebra ℚ_[p] S] [IsScalarTower ℚ ℚ_[p] S]

private theorem exists_diagonalPoint (eP : S →ₐ[ℚ_[p]] PadicAlgCl p) (hn : 0 < n)
    {d : (K →+* ℂ) → Fin n → PadicAlgCl p}
    (hd : ∀ (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p), (∀ s, γ (eP s) = eP s) →
      ∀ i k, d (GeometricChart.galoisCMEmbeddingPerm (θ := θ) γ i) k = γ (d i k))
    (m : Sˣ) (hm : ∀ i k, d i k * d (ComplexEmbedding.conjugate i) k.rev = eP (m : S)) :
    ∃ g : G, (∀ i, pointMatrices C (eP.restrictScalars ℚ) g i = Matrix.diagonal (d i)) ∧ μ g = m := by
  have hEquiv : IsEquivariantTuple (S := S) θ (eP.restrictScalars ℚ)
      (fun i => Matrix.diagonal (d i)) := by
    intro γ hγ i a b
    by_cases hab : a = b
    · subst b
      simpa only [Matrix.diagonal_apply_eq] using hd γ hγ i a
    · simp [hab]
  have hSim (i : K →+* ℂ) : Matrix.diagonal (d i) *
      (Matrix.of fun a b => Matrix.diagonal (d (ComplexEmbedding.conjugate i)) b.rev a.rev) =
        Matrix.diagonal (fun _ => eP (m : S)) := by
    have hAdj : (Matrix.of fun (a b : Fin n) =>
        Matrix.diagonal (d (ComplexEmbedding.conjugate i)) b.rev a.rev) =
        Matrix.diagonal (fun (k : Fin n) => d (ComplexEmbedding.conjugate i) k.rev) := by
      ext a b
      by_cases hab : a = b
      · subst b
        simp only [Matrix.of_apply, Matrix.diagonal_apply_eq]
      · have hrev : b.rev ≠ a.rev := fun h => hab (Fin.rev_inj.mp h).symm
        simp [hab, hrev]
    rw [hAdj, Matrix.diagonal_mul_diagonal]
    exact congrArg Matrix.diagonal (funext (hm i))
  obtain ⟨g, hg, hm⟩ := C.exists_pointMatrices_of_equivariant eP hn hEquiv m hSim
  exact ⟨g, congrFun hg, hm⟩

variable (eP : S →ₐ[ℚ_[p]] PadicAlgCl p)

local notation "eQ" => eP.restrictScalars ℚ
local notation "P" => (p : PadicAlgCl p)

/-- Normalize the diagonal of an upper triangular point by the integral powers
of `p` determined by its diagonal entries and multiplier. -/
theorem exists_isIwasawaExponent_of_upperTriangular (hn : 0 < n) {b : G}
    (hb : b ∈ upperTriangularPoints C eQ)
    (hm : ∃ m : ℤ, ‖eP (μ b : S)‖ = ‖P‖ ^ m)
    (hd : ∀ i k, ∃ d : ℤ, ‖pointMatrices C eQ b i k k‖ = ‖P‖ ^ d) :
    ∃ a : Cocharacter E n,
      IsIwasawaExponent hΦ C eQ (integralLevel C eQ) (QuotientGroup.mk b) a := by
  let B := pointMatrices C eQ b
  obtain ⟨m, hm⟩ := hm
  choose d hd using hd
  have hp := prime_norm_pos_lt_one (p := p)
  have hpow : Function.Injective (fun j : ℤ => ‖P‖ ^ j) :=
    zpow_right_injective₀ hp.1 hp.2.ne
  have hpL : P ≠ 0 := Nat.cast_ne_zero.mpr (Fact.out : p.Prime).ne_zero
  have hconj (i : K →+* ℂ) (k : Fin n) : d (ComplexEmbedding.conjugate i) k.rev = m - d i k := by
    have h := congrArg norm (pointMatrices_diag_mul_conjugate C eQ hn hb i k)
    change ‖B i k k * B (ComplexEmbedding.conjugate i) k.rev k.rev‖ = ‖eP (μ b : S)‖ at h
    rw [norm_mul, hd, hd, hm, ← zpow_add₀ hp.1.ne'] at h
    have := hpow h
    omega
  let a : Cocharacter E n := (m, fun τ k => d (Φ τ) k)
  have ha (i : K →+* ℂ) (k : Fin n) : labelledExponent hΦ a i k = d i k := by
    obtain ⟨⟨τ, orient⟩, rfl⟩ := (cmFactorEmbeddingEquiv Φ hΦ).surjective i
    rw [labelledExponent, Equiv.symm_apply_apply]
    cases orient
    · change m - d (Φ τ) k.rev = d (ComplexEmbedding.conjugate (Φ τ)) k
      simpa only [Fin.rev_rev] using (hconj (Φ τ) k.rev).symm
    · rfl
  have hB : IsEquivariantTuple (S := S) θ eQ B :=
    C.coordinatesOver_equivariant eQ hn (b.1.1 : S ⊗[ℚ] A)
  have hdEq (γ : PadicAlgCl p ≃ₐ[ℚ_[p]] PadicAlgCl p) (hγ : ∀ s, γ (eP s) = eP s)
      (i : K →+* ℂ) (k : Fin n) :
      d (GeometricChart.galoisCMEmbeddingPerm (θ := θ) γ i) k = d i k := by
    apply hpow
    change ‖P‖ ^ d (GeometricChart.galoisCMEmbeddingPerm (θ := θ) γ i) k = ‖P‖ ^ d i k
    rw [← hd, ← hd]
    change ‖B (GeometricChart.galoisCMEmbeddingPerm (θ := θ) γ i) k k‖ = ‖B i k k‖
    rw [hB γ hγ]
    rw [← PadicAlgCl.spectralNorm_eq, ← PadicAlgCl.spectralNorm_eq]
    exact (spectralNorm_eq_of_equiv γ (B i k k)).symm
  have hpS : (p : S) ≠ 0 :=
    fun h => hpL (by simpa only [map_natCast, map_zero] using congrArg eP h)
  let m₀ : Sˣ := Units.mk0 (p : S) hpS ^ m
  have hm₀ : eP (m₀ : S) = P ^ m := by
    simp only [m₀, Units.val_zpow_eq_zpow_val, Units.val_mk0, map_zpow₀, map_natCast]
  obtain ⟨t, htM, htμ⟩ := exists_diagonalPoint C eP hn (d := fun i k => P ^ d i k)
    (fun γ hγ i k => by rw [hdEq γ hγ, map_zpow₀, map_natCast]) m₀ (fun i k => by
      rw [hm₀, ← zpow_add₀ hpL, hconj, add_sub_cancel])
  have ht : IsCocharacterPoint hΦ C eQ a t := by
    refine ⟨?_, fun z => ?_⟩
    · change eP (μ t : S) = P ^ m
      rw [htμ, hm₀]
    · rw [htM]
      congr 1
      funext k
      rw [← ha, labelledExponent, Equiv.symm_apply_apply]
  obtain ⟨s, hsM, hsμ⟩ := exists_diagonalPoint C eP hn (fun γ hγ i k => hB γ hγ i k k)
    (μ b) (pointMatrices_diag_mul_conjugate C eQ hn hb)
  have htUpper : t ∈ upperTriangularPoints C eQ := fun i =>
    htM i ▸ Matrix.blockTriangular_diagonal _
  have hsUpper : s ∈ upperTriangularPoints C eQ := fun i =>
    hsM i ▸ Matrix.blockTriangular_diagonal _
  let k := t⁻¹ * s
  have hkUpper : k ∈ upperTriangularPoints C eQ := mul_mem (inv_mem htUpper) hsUpper
  have hkM (i : K →+* ℂ) : pointMatrices C eQ k i =
      Matrix.diagonal (fun j => P ^ (-d i j) * B i j j) := by
    rw [pointMatrices_mul, cocharacterPoint_inverse hΦ C eQ ht, hsM,
      Matrix.diagonal_mul_diagonal]
    simp only [ha, B]
  have hkNorm (i : K →+* ℂ) (j : Fin n) : ‖P ^ (-d i j) * B i j j‖ = 1 := by
    rw [norm_mul, norm_zpow, hd, ← zpow_add₀ hp.1.ne', neg_add_cancel, zpow_zero]
  have hkInv (i : K →+* ℂ) : pointMatrices C eQ k⁻¹ i =
      Matrix.diagonal (fun j => (P ^ (-d i j) * B i j j)⁻¹) := by
    rw [← Matrix.inv_eq_left_inv (pointMatrices_inv_mul C eQ k i), hkM]
    apply Matrix.inv_eq_left_inv
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1
    funext j
    exact inv_mul_cancel₀ (mul_ne_zero (zpow_ne_zero _ hpL)
      (pointMatrices_diag_ne_zero C eQ hb i j))
  have hk : k ∈ integralLevel C eQ := (mem_integralLevel_iff C eQ _).mpr ⟨
    fun i a b => by
      rw [hkM, Matrix.diagonal_apply]
      split_ifs with h
      · rw [mem_geometricIntegers_iff_norm_le_one, hkNorm]
      · exact zero_mem _,
    fun i a b => by
      rw [hkInv, Matrix.diagonal_apply]
      split_ifs with h
      · rw [mem_geometricIntegers_iff_norm_le_one, norm_inv, hkNorm, inv_one]
      · exact zero_mem _⟩
  let u := t⁻¹ * b * k⁻¹
  have htB : t⁻¹ * b ∈ upperTriangularPoints C eQ := mul_mem (inv_mem htUpper) hb
  have huUpper : u ∈ upperTriangularPoints C eQ := mul_mem htB (inv_mem hkUpper)
  have huDiag (i : K →+* ℂ) (j : Fin n) : pointMatrices C eQ u i j j = 1 := by
    change pointMatrices C eQ (t⁻¹ * b * k⁻¹) i j j = 1
    rw [pointMatrices_diag_mul C eQ htB (inv_mem hkUpper),
      pointMatrices_diag_mul C eQ (inv_mem htUpper) hb, cocharacterPoint_inverse hΦ C eQ ht,
      hkInv, Matrix.diagonal_apply_eq, Matrix.diagonal_apply_eq, ha]
    exact mul_inv_cancel₀ (mul_ne_zero (zpow_ne_zero _ hpL) (pointMatrices_diag_ne_zero C eQ hb i j))
  have hu : IsUpperUnipotent C eQ u := by
    refine ⟨?_, huDiag, fun i _ _ hij => huUpper i hij⟩
    change μ (t⁻¹ * b * (t⁻¹ * s)⁻¹) = 1
    rw [map_mul, map_mul, map_inv, map_inv, map_mul, map_inv, hsμ]
    group
  refine ⟨a, t, u, ht, hu, QuotientGroup.eq.mpr ?_⟩
  change b⁻¹ * (t * u) ∈ integralLevel C eQ
  have he : b⁻¹ * (t * u) = k⁻¹ := by dsimp only [u]; group
  exact he.symm ▸ inv_mem hk

end Normalization

end Langlands.Shimura.KottwitzLocal

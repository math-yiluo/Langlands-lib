import Langlands.Shimura.Unitary.KottwitzSatakeDominant
import Langlands.Shimura.Unitary.KottwitzSatakeCocharacterPoints

/-! # Integral lifts of relative Weyl elements -/

noncomputable section

open NumberField
open scoped Classical TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1000000

universe u v w uS

namespace Langlands.Shimura.KottwitzLocal

open KottwitzUnramified KottwitzDual Langlands.Weil.Local

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {n p : ℕ} [Fact p.Prime]
variable {c : UnramifiedChart σ (rationalPrimePlace p) n} {θ : ℂ →+* PadicAlgCl p}
variable {Φ : (E →+* ℝ) → (K →+* ℂ)} (hΦ : IsCMSection E K Φ)
variable (C : GeometricChart c θ)
variable {S : Type uS} [Field S] [Algebra ℚ S] (e : S →ₐ[ℚ] PadicAlgCl p)

private local instance (F : PadicField.{uS} p) : CharZero F.Carrier :=
  Algebra.charZero_of_charZero (Padic p) F.Carrier

private def weylInverseAtFactor (s : (E →+* ℝ) → Equiv.Perm (Fin n))
    (x : (E →+* ℝ) × Bool) : Equiv.Perm (Fin n) :=
  if x.2 then (s x.1).symm else Fin.revPerm * (s x.1).symm * Fin.revPerm

omit [NumberField E] [IsTotallyReal E] in
private theorem weylInverseAtFactor_cmSwap (s : (E →+* ℝ) → Equiv.Perm (Fin n))
    (x : (E →+* ℝ) × Bool) :
    weylInverseAtFactor s (cmSwap _ x) =
      Fin.revPerm * weylInverseAtFactor s x * Fin.revPerm := by
  obtain ⟨τ, b⟩ := x
  cases b <;> ext k <;> simp [weylInverseAtFactor, Equiv.Perm.mul_apply]

omit [NumberField E] [IsTotallyReal E] in
private theorem weylInverseAtFactor_fixed {G : CMPerm (E →+* ℝ)}
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} (hs : IsGaloisFixedWeylElement G s)
    (x : (E →+* ℝ) × Bool) :
    weylInverseAtFactor s ((G : Equiv.Perm _) x) = weylInverseAtFactor s x := by
  have h := (isGaloisFixedWeylElement_iff G s).mp hs
  have key (τ : E →+* ℝ) :
      weylInverseAtFactor s ((G : Equiv.Perm _) (τ, true)) =
        weylInverseAtFactor s (τ, true) := by
    rw [CMPerm.apply_eq_base]
    ext k : 1
    cases hc : CMPerm.crosses G τ with
    | false =>
        simpa [weylInverseAtFactor, hc, cocharIndexPerm] using h τ k
    | true =>
        simpa [weylInverseAtFactor, hc, cocharIndexPerm, Equiv.Perm.mul_apply] using
          congrArg Fin.rev (h τ k)
  obtain ⟨τ, b⟩ := x
  cases b
  · change weylInverseAtFactor s ((G : Equiv.Perm _) (cmSwap _ (τ, true))) =
      weylInverseAtFactor s (cmSwap _ (τ, true))
    rw [CMPerm.apply_cmSwap, weylInverseAtFactor_cmSwap, key, weylInverseAtFactor_cmSwap]
  · exact key τ

/-- Inverse Weyl permutations on matrix indices at the geometric labels. -/
def labelledWeylInverse (s : (E →+* ℝ) → Equiv.Perm (Fin n)) (i : K →+* ℂ) :
    Equiv.Perm (Fin n) :=
  weylInverseAtFactor s ((cmFactorEmbeddingEquiv Φ hΦ).symm i)

theorem labelledWeylInverse_conj (s : (E →+* ℝ) → Equiv.Perm (Fin n)) (i : K →+* ℂ) :
    labelledWeylInverse hΦ s (ComplexEmbedding.conjugate i) =
      Fin.revPerm * labelledWeylInverse hΦ s i * Fin.revPerm := by
  rw [labelledWeylInverse, cmFactorEmbeddingEquiv_symm_conjugate, weylInverseAtFactor_cmSwap]
  rfl

theorem labelledWeylInverse_frobenius {r : ℕ}
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)}
    (hs : IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ ^ r) s) (i : K →+* ℂ) :
    labelledWeylInverse hΦ s ((frobeniusPerm K p θ ^ r) i) = labelledWeylInverse hΦ s i := by
  let x := (cmFactorEmbeddingEquiv Φ hΦ).symm i
  simpa only [labelledWeylInverse, frobeniusCMPerm, ofEmbeddingPerm_pow_apply, x,
    Equiv.apply_symm_apply] using weylInverseAtFactor_fixed hs x

theorem labelledExponent_weylAct (s : (E →+* ℝ) → Equiv.Perm (Fin n))
    (a : Cocharacter E n) (i : K →+* ℂ) (k : Fin n) :
    labelledExponent hΦ (weylAct s a) i k =
      labelledExponent hΦ a i (labelledWeylInverse hΦ s i k) := by
  unfold labelledExponent labelledWeylInverse
  obtain ⟨τ, b⟩ := (cmFactorEmbeddingEquiv Φ hΦ).symm i
  cases b <;> simp [cocharExtend, weylAct, weylInverseAtFactor, Equiv.Perm.mul_apply]

/-- A lift represented at each label by the compatible permutation matrix. -/
def IsWeylPoint (s : (E →+* ℝ) → Equiv.Perm (Fin n)) (g : σ.rationalInvolution.Points S) :
    Prop :=
  ∀ i, pointMatrices C e g i = (labelledWeylInverse hΦ s i).permMatrix (PadicAlgCl p)

private theorem weylPermMatrix_entry (π : Equiv.Perm (Fin n)) (a b : Fin n) :
    (π.permMatrix (PadicAlgCl p)) a b = if π a = b then 1 else 0 := by
  simp [Equiv.Perm.permMatrix, PEquiv.toMatrix_apply, Option.mem_def]

private theorem weylPermMatrix_diag_conjugate (π : Equiv.Perm (Fin n))
    (d : Fin n → PadicAlgCl p) :
    π.permMatrix (PadicAlgCl p) * Matrix.diagonal d * (π⁻¹).permMatrix (PadicAlgCl p) =
      Matrix.diagonal (d ∘ π) := by
  ext a b
  rw [Matrix.mul_apply, Finset.sum_eq_single (π a)]
  · rw [Matrix.mul_diagonal, weylPermMatrix_entry, ite_eq_left rfl, one_mul, weylPermMatrix_entry]
    by_cases hab : a = b <;> simp [Equiv.Perm.inv_def, hab, mul_comm]
  · intro l _ hl
    rw [Matrix.mul_diagonal, weylPermMatrix_entry, ite_eq_right (Ne.symm hl), zero_mul, zero_mul]
  · simp

theorem IsWeylPoint.conj_cocharacterPoint
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)} {g t : σ.rationalInvolution.Points S}
    {a : Cocharacter E n} (hg : IsWeylPoint hΦ C e s g)
    (ht : IsCocharacterPoint hΦ C e a t) :
    IsCocharacterPoint hΦ C e (weylAct s a) (g * t * g⁻¹) := by
  refine ⟨?_, fun x => ?_⟩
  · let m := AlgebraInvolution.Points.multiplier σ.rationalInvolution S
    have hm : m (g * t * g⁻¹) = m t := by
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]
    change e (m (g * t * g⁻¹) : S) = (p : PadicAlgCl p) ^ a.1
    rw [hm]
    exact ht.1
  · let i := cmFactorEmbeddingEquiv Φ hΦ x
    let π := labelledWeylInverse hΦ s i
    have hπ : (π⁻¹).permMatrix (PadicAlgCl p) * π.permMatrix (PadicAlgCl p) = 1 := by
      rw [← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one]
    have hginv : pointMatrices C e g⁻¹ i = (π⁻¹).permMatrix (PadicAlgCl p) := calc
      _ = 1 * pointMatrices C e g⁻¹ i := (Matrix.one_mul _).symm
      _ = (π⁻¹).permMatrix (PadicAlgCl p) * π.permMatrix (PadicAlgCl p) *
          pointMatrices C e g⁻¹ i := by rw [hπ]
      _ = _ := by rw [Matrix.mul_assoc, ← hg i, pointMatrices_mul_inv, Matrix.mul_one]
    change pointMatrices C e (g * t * g⁻¹) i = _
    rw [pointMatrices_mul, pointMatrices_mul, hg i, hginv, ht.2 x,
      weylPermMatrix_diag_conjugate]
    congr 1
    funext k
    have h := labelledExponent_weylAct hΦ s a i k
    simpa only [labelledExponent, i, Equiv.symm_apply_apply, Function.comp_apply] using
      congrArg (fun z : ℤ => (p : PadicAlgCl p) ^ z) h.symm

private theorem exists_integralWeylPoint_of_descent (hn : 0 < n)
    (s : (E →+* ℝ) → Equiv.Perm (Fin n))
    (hdescend : ∀ j : Bool, ∃ x : S ⊗[ℚ] A, C.coordinatesOver e x =
      fun i => (if j then labelledWeylInverse hΦ s i else
        (labelledWeylInverse hΦ s i)⁻¹).permMatrix (PadicAlgCl p)) :
    ∃ g ∈ integralLevel C e, IsWeylPoint hΦ C e s g := by
  let π := labelledWeylInverse hΦ s
  obtain ⟨x, hx⟩ := hdescend true
  obtain ⟨y, hy⟩ := hdescend false
  change C.coordinatesOver e x = fun i => (π i).permMatrix (PadicAlgCl p) at hx
  change C.coordinatesOver e y = fun i => ((π i)⁻¹).permMatrix (PadicAlgCl p) at hy
  have hxy : x * y = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    simp only [Pi.mul_apply, ← Matrix.permMatrix_mul, inv_mul_cancel, Matrix.permMatrix_one,
      Pi.one_apply])
  have hyx : y * x = 1 := C.coordinatesOver_injective e (by
    rw [map_mul, hx, hy, map_one]
    funext i
    simp only [Pi.mul_apply, ← Matrix.permMatrix_mul, mul_inv_cancel, Matrix.permMatrix_one,
      Pi.one_apply])
  have hstar : σ.rationalInvolution.baseChange S x = y := C.coordinatesOver_injective e (by
    funext i
    ext k l
    rw [C.coordinatesOver_involution e hn, hx, hy]
    have hπ := labelledWeylInverse_conj hΦ s i
    change π (ComplexEmbedding.conjugate i) = Fin.revPerm * π i * Fin.revPerm at hπ
    simp only [weylPermMatrix_entry, hπ, Equiv.Perm.mul_apply, Fin.revPerm_apply, Fin.rev_rev,
      Fin.rev_inj, Equiv.Perm.inv_def]
    simp only [← (π i).eq_symm_apply]
    simp only [eq_comm])
  let g : σ.rationalInvolution.Points S := ⟨(⟨x, y, hxy, hyx⟩, 1), by
    rw [(σ.rationalInvolution.baseChange S).mem_similitudes_iff]
    change x * σ.rationalInvolution.baseChange S x = algebraMap S (S ⊗[ℚ] A) (1 : S)
    rw [hstar, hxy, map_one]⟩
  have hint (π' : Equiv.Perm (Fin n)) (k l : Fin n) :
      π'.permMatrix (PadicAlgCl p) k l ∈ geometricIntegers p := by
    rw [weylPermMatrix_entry]
    split_ifs
    · exact one_mem _
    · exact zero_mem _
  refine ⟨g, (mem_integralLevel_iff C e g).mpr ?_, fun i => congrFun hx i⟩
  change (∀ i k l, C.coordinatesOver e x i k l ∈ geometricIntegers p) ∧
    (∀ i k l, C.coordinatesOver e y i k l ∈ geometricIntegers p)
  rw [hx, hy]
  exact ⟨fun i => hint (π i), fun i => hint (π i)⁻¹⟩

private theorem weylPermMatrix_mem_base (π : Equiv.Perm (Fin n)) (k l : Fin n) :
    π.permMatrix (PadicAlgCl p) k l ∈ Set.range (algebraMap (Padic p) (PadicAlgCl p)) := by
  rw [weylPermMatrix_entry]
  split_ifs
  · exact ⟨1, map_one _⟩
  · exact ⟨0, map_zero _⟩

variable [Module.Finite ℚ A]

/-- Relative Weyl elements lift to the integral level over an unramified extension. -/
theorem exists_extensionWeylPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K) {r : ℕ}
    (X : FrobeniusExtension.{uS} p r) {s : (E →+* ℝ) → Equiv.Perm (Fin n)}
    (hs : IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ ^ r) s) :
    ∃ g ∈ integralLevel C (X.embedding.restrictScalars ℚ),
      IsWeylPoint hΦ C (X.embedding.restrictScalars ℚ) s g := by
  apply exists_integralWeylPoint_of_descent hΦ C (X.embedding.restrictScalars ℚ) hn s
  intro j
  exact C.exists_coordinatesOver_eq hn hunr X _
    (fun _ => weylPermMatrix_mem_base _) (fun i => by rw [labelledWeylInverse_frobenius hΦ hs i])

/-- Relative Weyl elements lift to the hyperspecial level of the base chart. -/
theorem exists_baseWeylPoint (hn : 0 < n)
    (hunr : IsUnramifiedAt (rationalPrimePlace p) K)
    {s : (E →+* ℝ) → Equiv.Perm (Fin n)}
    (hs : IsGaloisFixedWeylElement (frobeniusCMPerm hΦ θ) s) :
    ∃ g ∈ c.level, IsWeylPoint hΦ C (baseEmbedding p) s g := by
  rw [← integralLevel_base C]
  apply exists_integralWeylPoint_of_descent hΦ C (baseEmbedding p) hn s
  intro j
  have hF := labelledWeylInverse_frobenius hΦ (r := 1) (by simpa using hs)
  simp only [pow_one] at hF
  exact C.exists_coordinatesOver_base_eq hn hunr _
    (fun _ => weylPermMatrix_mem_base _) (fun i => by rw [hF i])

end Langlands.Shimura.KottwitzLocal

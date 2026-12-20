import Langlands.Endoscopy.Tempered.LieDimensionStatement
import Mathlib.LinearAlgebra.Matrix.ConjTranspose

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Module
open scoped _root_.Matrix
namespace LieDimension

variable {F I : Type} [Field F] [Fintype I]

private abbrev Above (I : Type) [LinearOrder I] := {p : I × I // p.1 < p.2}

private theorem count (I : Type) [Fintype I] [LinearOrder I] :
    2 * Fintype.card (Above I) + Fintype.card I = Fintype.card I * Fintype.card I := by
  let f : Above I ⊕ Above I ⊕ I → I × I := Sum.elim Subtype.val
    (Sum.elim (fun x => x.val.swap) (fun i => (i,i)))
  have hf : Function.Bijective f := by
    constructor
    · rintro (⟨⟨i,j⟩,h⟩|⟨⟨i,j⟩,h⟩|i) (⟨⟨k,l⟩,h'⟩|⟨⟨k,l⟩,h'⟩|k) he <;>
        simp [f] at * <;> grind
    · rintro ⟨i,j⟩
      rcases lt_trichotomy i j with h | h | h
      · exact ⟨.inl ⟨(i,j),h⟩, rfl⟩
      · exact ⟨.inr (.inr i), by simp [f,h]⟩
      · exact ⟨.inr (.inl ⟨(j,i),h⟩),rfl⟩
  have h := Fintype.card_congr (Equiv.ofBijective f hf)
  rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod] at h
  omega

private def defect (J : Matrix I I F) : Matrix I I F →ₗ[F] Matrix I I F where
  toFun X := Xᵀ * J + J * X
  map_add' X Y := by simp [Matrix.add_mul, Matrix.mul_add, add_add_add_comm]
  map_smul' c X := by simp [smul_add]

private def top [LinearOrder I] (J : Matrix I I F) : Matrix I I F →ₗ[F] (Above I → F) where
  toFun X p := defect J X p.val.1 p.val.2
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

private def diag (J : Matrix I I F) : Matrix I I F →ₗ[F] (I → F) where
  toFun X i := defect J X i i
  map_add' X Y := by ext; simp
  map_smul' c X := by ext; simp

private theorem constraint {W : Type} [AddCommGroup W] [Module F W] [FiniteDimensional F W]
    (f : Matrix I I F →ₗ[F] W) (L : Submodule F (Matrix I I F)) (h : LinearMap.ker f ≤ L) :
    Fintype.card I * Fintype.card I ≤ finrank F W + finrank F L := by
  have he := f.finrank_range_add_finrank_ker
  rw [finrank_matrix, finrank_self, mul_one] at he
  rw [← he]
  exact Nat.add_le_add (Submodule.finrank_le _) (Submodule.finrank_mono h)

private theorem symm (J : Matrix I I F) (hJ : Jᵀ = J)
    (L : Submodule F (Matrix I I F)) (hl : ∀ X, Xᵀ * J + J * X = 0 → X ∈ L) :
    Fintype.card I * Fintype.card I ≤ 2 * finrank F L + Fintype.card I := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have h : LinearMap.ker ((top J).prod (diag J)) ≤ L := by
    intro X hx
    rw [LinearMap.mem_ker, LinearMap.prod_apply, Prod.mk_eq_zero] at hx
    have he : (defect J X)ᵀ = defect J X := by
      change (Xᵀ * J + J * X)ᵀ = Xᵀ * J + J * X
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        hJ, Matrix.transpose_transpose, add_comm]
    apply hl X
    change defect J X = 0
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact congrFun hx.1 ⟨(i,j),hij⟩
    · exact congrFun hx.2 i
    · rw [← he, Matrix.transpose_apply]
      exact congrFun hx.1 ⟨(j,i),hij⟩
  have hh := constraint _ L h
  rw [finrank_prod, finrank_fintype_fun_eq_card, finrank_fintype_fun_eq_card] at hh
  have := count I
  omega

private theorem skew [CharZero F] (J : Matrix I I F) (hJ : Jᵀ = -J)
    (L : Submodule F (Matrix I I F)) (hl : ∀ X, Xᵀ * J + J * X = 0 → X ∈ L) :
    Fintype.card I * Fintype.card I + Fintype.card I ≤ 2 * finrank F L := by
  let : LinearOrder I := LinearOrder.lift' (Fintype.equivFin I) (Fintype.equivFin I).injective
  have h : LinearMap.ker (top J) ≤ L := by
    intro X hx
    rw [LinearMap.mem_ker] at hx
    have he : (defect J X)ᵀ = -defect J X := by
      change (Xᵀ * J + J * X)ᵀ = -(Xᵀ * J + J * X)
      rw [Matrix.transpose_add, Matrix.transpose_mul, Matrix.transpose_mul,
        hJ, Matrix.transpose_transpose, Matrix.neg_mul, Matrix.mul_neg, neg_add_rev]
    apply hl X
    change defect J X = 0
    ext i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact congrFun hx ⟨(i,j),hij⟩
    · have hh : defect J X i i = -defect J X i i := congrArg (fun M => M i i) he
      change defect J X i i = 0
      linear_combination hh / 2
    · have hh : defect J X j i = -defect J X i j := congrArg (fun M => M i j) he
      have hz : defect J X j i = 0 := congrFun hx ⟨(j,i),hij⟩
      exact neg_eq_zero.mp (hh.symm.trans hz)
  have hh := constraint _ L h
  rw [finrank_fintype_fun_eq_card] at hh
  have := count I
  omega

open UnitaryRegular TraceCartan Shimura.KottwitzDual

private theorem unitary_bound [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ) :
    n * n ≤ finrank F (UnitaryRegular.lieSpace a n) := by
  let M := Matrix (Fin n) (Fin n) (Extension a)
  let L := UnitaryRegular.lieSpace a n
  let J := signedAntidiagonal n (Extension a)
  let adj (X : M) := Jᵀ * Xᴴ * J
  have skew_mem (X : M) : X - adj X ∈ L := by
    have hJ : Jᴴ = Jᵀ := by
      ext i j : 1
      simp [J, signedAntidiagonal, apply_ite star]
    have hJ' : Jᵀᴴ = J := by rw [← hJ, Matrix.conjTranspose_conjTranspose]
    have hc : X * (J * J) = J * J * X := by
      rw [show J * J = Matrix.scalar _ ((-1 : Extension a) ^ (n - 1)) from
        signedAntidiagonal_mul_self n _]
      exact (Matrix.scalar_commute _ (Commute.all _) _).eq.symm
    have h₁ : (adj X)ᴴ * J = J * X := by
      unfold adj
      rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, hJ, hJ',
        Matrix.conjTranspose_conjTranspose, mul_assoc, mul_assoc, hc,
        ← mul_assoc, ← mul_assoc, signedAntidiagonal_transpose_mul, one_mul]
    have h₂ : J * adj X = Xᴴ * J := by
      unfold adj
      rw [← mul_assoc, ← mul_assoc, signedAntidiagonal_mul_transpose, one_mul]
    change (X - adj X)ᴴ * J + J * (X - adj X) = 0
    rw [Matrix.conjTranspose_sub, Matrix.sub_mul, Matrix.mul_sub, h₁, h₂,
      sub_add_sub_cancel, sub_self]
  have hs (z : Extension a) (X : M) : adj (z • X) = star z • adj X := by
    unfold adj
    rw [Matrix.conjTranspose_smul, Matrix.mul_smul, Matrix.smul_mul]
  let P : M →ₗ[F] L := {
    toFun := fun X => ⟨X - adj X, skew_mem X⟩
    map_add' := by
      intro X Y
      apply Subtype.ext
      change X + Y - adj (X + Y) = X - adj X + (Y - adj Y)
      unfold adj
      rw [Matrix.conjTranspose_add, Matrix.mul_add, Matrix.add_mul, add_sub_add_comm]
    map_smul' := by
      intro c X
      apply Subtype.ext
      have h : star (algebraMap F (Extension a) c) = algebraMap F (Extension a) c :=
        (conjugation a).commutes c
      change c • X - adj (c • X) = c • (X - adj X)
      rw [← IsScalarTower.algebraMap_smul (Extension a) c X, hs, h, smul_sub,
        IsScalarTower.algebraMap_smul, IsScalarTower.algebraMap_smul] }
  let τ : Extension a := ⟨0,1⟩
  have hτ : τ ≠ 0 := fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz : (1 : F) = 0)
  have ht : star τ = -τ := by ext <;> simp [τ]
  let Q : M →ₗ[F] M := {
    toFun := fun X => τ • X
    map_add' := smul_add τ
    map_smul' := fun c X => smul_comm τ c X }
  have hi : Function.Injective (P.prod (P.comp Q)) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro X hx
    rw [LinearMap.prod_apply, Prod.mk_eq_zero] at hx
    have h₁ : X - adj X = 0 := congrArg Subtype.val hx.1
    have h₂ : τ • X - adj (τ • X) = 0 := congrArg Subtype.val hx.2
    rw [hs, ht, neg_smul, ← sub_eq_zero.mp h₁, sub_neg_eq_add, ← two_smul (Extension a),
      smul_eq_zero, smul_eq_zero] at h₂
    exact (h₂.resolve_left two_ne_zero).resolve_left hτ
  have hr := LinearMap.finrank_le_finrank_of_injective hi
  unfold M at hr
  rw [finrank_matrix, Fintype.card_fin, QuadraticAlgebra.finrank_eq_two, finrank_prod] at hr
  change n * n ≤ finrank F L
  omega

end LieDimension
open LieDimension

theorem lieDimension : LieDimensionStatement := by
  intro F _ _
  refine ⟨fun n => ?_, fun n => ?_, fun m d => ?_, unitary_bound⟩
  · have h : (SplitBC.gram .sp n F)ᵀ = -SplitBC.gram .sp n F := by
      ext i j
      by_cases he : j = i.rev
      · subst j
        have hi : n ≤ i.rev.val ↔ ¬n ≤ i.val := by
          rw [Fin.val_rev]; unfold SplitBC.Index SplitBC.size at i; simp [SplitBC.size]; omega
        simp only [Matrix.transpose_apply, Matrix.neg_apply, SplitBC.gram, Matrix.of_apply,
          Fin.rev_rev, ite_true, true_and, hi]
        split_ifs <;> simp_all
      · have he' : i ≠ j.rev := fun hx => he (by rw [hx, Fin.rev_rev])
        simp [SplitBC.gram, he, he']
    have hh := skew _ h (SplitBC.lieSpace .sp n F) (fun _ hx => hx)
    rw [show Fintype.card (SplitBC.Index .sp n) = 2*n from Fintype.card_fin _] at hh
    nlinarith
  · have h : (SplitBC.gram .oddSO n F)ᵀ = SplitBC.gram .oddSO n F := by
      ext i j
      have he : i = j.rev ↔ j = i.rev := Fin.rev_eq_iff.symm.trans eq_comm
      simp [SplitBC.gram, he]
    have hh := symm _ h (SplitBC.lieSpace .oddSO n F) (fun _ hx => hx)
    rw [show Fintype.card (SplitBC.Index .oddSO n) = 2*n+1 from Fintype.card_fin _] at hh
    nlinarith
  · have h : (EvenOrthogonal.gram m d)ᵀ = EvenOrthogonal.gram m d := by
      ext i j
      simpa [EvenOrthogonal.gram, RingInvo.conj] using!
        (EvenOrthogonal.form m d).conj_swap (Pi.single i 1) (Pi.single j 1)
    have hh := symm _ h (EvenOrthogonal.lieSpace m d) (fun _ hx => hx)
    simp only [EvenOrthogonal.Index, EvenOrthogonal.Half, Fintype.card_sum, Fintype.card_option,
      Fintype.card_fin] at hh
    nlinarith

end Langlands.Endoscopy.Tempered

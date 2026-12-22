import Langlands.Endoscopy.GenericIntertwining.ArchimedeanOrthogonalCharts
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanClassicalLevi
import Langlands.Endoscopy.GenericIntertwining.ArchimedeanFlagInduction

/-! Split orthogonal flags reaching a maximal isotropic plane. -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining.ClassicalForm
open Langlands.RealReductive Langlands.Shimura SelfDualBlocks EvenOrthogonal.MatrixModel
open scoped _root_.Matrix

variable {n : ℕ} {l : Fin n → ℤ}

/-- Put the negative axes first and their partners in the same order second. -/
def wingCoordinates (hd : IsSelfDual l) (hn : ∀ i, l i ≠ 0) :
    ({i // l i < 0} ⊕ {i // l i < 0}) ≃ Fin n where
  toFun := Sum.elim Subtype.val (fun i => i.val.rev)
  invFun i := if h : l i < 0 then .inl ⟨i,h⟩ else .inr ⟨i.rev, by rw [hd]; have := hn i; omega⟩
  left_inv := by
    rintro (i|i)
    · simp [i.property]
    · have h : ¬ l i.val.rev < 0 := by rw [hd]; have := i.property; omega
      simp [h]
  right_inv i := by by_cases h : l i < 0 <;> simp [h]

variable (m : ℕ) (K : Type*) [RCLike K] (lab : Coord m → ℤ)
  (hd : IsSelfDual lab) (hn : ∀ i, lab i ≠ 0)

include hd hn in
theorem wing_det (g : evenO m true K) (hg : IsUpper lab g.val.val) : g.val.val.det = 1 := by
  let I := {i // lab i < 0}
  let e := wingCoordinates hd hn
  let X := g.val.val
  let Y := X.submatrix e e
  have hz (i j : I) : X i.val.rev j = 0 := by
    apply hg
    rw [hd]
    have := i.property
    have := j.property
    omega
  have h₀ : Y.toBlocks₂₁ = 0 := Matrix.ext hz
  have hform : Xᵀ * (monomial Fin.revPerm (1 : Coord m → Kˣ)).val * X =
      (monomial Fin.revPerm (1 : Coord m → Kˣ)).val := g.property
  have hprod : Y.toBlocks₁₁ᵀ * Y.toBlocks₂₂ = 1 := by
    ext i j
    have h := Matrix.ext_iff.mpr hform i.val j.val.rev
    rw [transpose_mul_monomial_mul_apply, monomial_apply, ← e.sum_comp, Fintype.sum_sum_type] at h
    simp only [Pi.one_apply, Units.val_one, Fin.revPerm_apply, mul_one, Fin.rev_rev] at h
    change (∑ k : I, X k.val.rev i * X k.val j.val.rev) +
      (∑ k : I, X k.val.rev.rev i * X k.val.rev j.val.rev) = _ at h
    simp only [hz, zero_mul, Finset.sum_const_zero, zero_add, Fin.rev_rev, Subtype.val_inj] at h
    rw [Matrix.one_apply, Matrix.mul_apply]
    exact h
  have hdet := congrArg Matrix.det hprod
  rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_one] at hdet
  have hb := Matrix.fromBlocks_toBlocks Y
  rw [h₀] at hb
  change X.det = 1
  rw [← Matrix.det_submatrix_equiv_self e X, ← show _ = X.submatrix e e from hb,
    Matrix.det_fromBlocks_zero₂₁]
  exact hdet

variable [IsModuleTopology ℝ (evenMat m K)]
  (hp : (AlgebraInvolution.ofStar : AlgebraInvolution ℝ (evenMat m K)).IsPositive)
local notation "C" => evenCharts m true K hp
local notation "P" => FlagPair.pair (specialFlag m true K hp lab hd)

include hn in
theorem wing_induction (g : evenO m true K) : IsUpper lab g.val.val ↔
    ∃ h ∈ (P).inductionSubgroup, g = (C).inc h := by
  have hs := special_scalar m true K hp (by simp) lab hd (by
    rintro _ ⟨i,j,_,hi,_⟩; exact hn i hi)
  have hu (h : evenSO m true K) : h ∈ (P).inductionSubgroup ↔ IsUpper lab ((C).inc h).val.val :=
    (specialFlag m true K hp lab hd).mem_induction_iff_of_scalar hs h
  constructor
  · intro hg
    rcases (C).cover g with ⟨h,rfl⟩ | ⟨h,rfl⟩
    · exact ⟨h,(hu h).mpr hg,rfl⟩
    · have he := wing_det m K lab hd hn _ hg
      change ((reflection m true K).val * ((C).inc h).val.val).det = 1 at he
      rw [Matrix.det_mul,reflection_det,det_inc,mul_one] at he
      norm_num at he
  · rintro ⟨h,hh,rfl⟩
    exact (hu h).mp hh

include hn in
theorem wing_levi (g : evenO m true K) : IsBlockDiagonal lab g.val.val ↔
    ∃ h ∈ (P).leviSubgroup, g = (C).inc h := by
  have hs := special_scalar m true K hp (by simp) lab hd (by
    rintro _ ⟨i,j,_,hi,_⟩; exact hn i hi)
  have hu (h : evenSO m true K) : h ∈ (P).leviSubgroup ↔ IsBlockDiagonal lab ((C).inc h).val.val :=
    (specialFlag m true K hp lab hd).mem_levi_iff_of_scalar hs h
  constructor
  · intro hg
    obtain ⟨h,_,rfl⟩ := (wing_induction m K lab hd hn hp g).mp (fun i j h => hg i j h.ne')
    exact ⟨h,(hu h).mpr hg,rfl⟩
  · rintro ⟨h,hh,rfl⟩
    exact (hu h).mp hh

end Langlands.Endoscopy.GenericIntertwining.ClassicalForm

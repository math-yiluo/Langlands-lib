import Langlands.Endoscopy.GenericIntertwining.UnitaryResidualTorus
import Langlands.Endoscopy.GenericIntertwining.UnitaryResidualParityProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalResidualDiagonalProof
import Langlands.Endoscopy.GenericIntertwining.ClassicalBlockDiagonalsProof
import Langlands.Endoscopy.GenericIntertwining.SplitBCTorusProof

/-! # Reversal and the conjugate pairing on the middle interval -/

noncomputable section
namespace Langlands.Endoscopy.GenericIntertwining

open ClassicalReflection.Tower QuasiSplitUnitary Parameter ArtinBlocks Weil.Local
open ClassicalTits GLBlocks _root_.Matrix
open _root_.Langlands.LocalFactor.CommonClosure
open scoped Classical

universe u
namespace UnitaryBlocks

variable {m : ℕ}

private lemma adjoint_eq {A Y B : ComplexGL m}
    (h : Y.val.transpose * B.val * A.val = B.val) :
    Y.val.transpose = (B * A⁻¹ * B⁻¹).val := by
  rw [Units.val_mul, Units.val_mul]
  conv_rhs => lhs; lhs; rw [← h]
  rw [mul_assoc _ A.val, Units.mul_inv, mul_one, mul_assoc, Units.mul_inv, mul_one]

private lemma paired {W : Type u} [Group W] [TopologicalSpace W]
    (X : LRep .nonarchimedean W m) (z : LSource .nonarchimedean W) :
    ∃ t : Fin m → Additive ℂˣ, IndexedDiagonal (X.val z) (fun j => ((t j).toMul : ℂ)) ∧
      ∀ Y B : ComplexGL m, Y.val.transpose * B.val * (X.val z).val = B.val →
        IndexedDiagonal Y (fun j : Fin m => ((-t j.rev).toMul : ℂ)) := by
  obtain ⟨C,U,hC,hU⟩ := triangular_form (X.val z)
  have hn : U.val.det ≠ 0 := (GeneralLinearGroup.det U).ne_zero
  rw [det_of_isUpperTriangular hU] at hn
  let t : Fin m → Additive ℂˣ := fun j =>
    .ofMul (Units.mk0 _ (Finset.prod_ne_zero_iff.mp hn j (Finset.mem_univ _)))
  refine ⟨t,⟨Equiv.refl _,C,U,hC,hU,fun _ => rfl⟩,?_⟩
  intro Y B h
  let S := GeneralLinear.inverseTranspose m ℂ B
  have hY : Y = S * (dualL X).val z * S⁻¹ := by
    apply Units.ext
    rw [← transpose_transpose Y.val, adjoint_eq h, Units.val_mul, Units.val_mul,
      transpose_mul, transpose_mul, mul_assoc]
    rfl
  obtain ⟨f,D,V,hD,hV,hd⟩ := (classicalBlockDiagonals z X C U hC hU).1 (dualL X) rfl
  refine ⟨f.trans Fin.revPerm,S * D,V,?_,hV,?_⟩
  · rw [hY,hD]; group
  · intro j
    change V.val j j = ((-t (f j).rev.rev).toMul : ℂ)
    rw [Fin.rev_rev,toMul_neg,Units.val_inv_eq_inv_val]
    exact hd j

private def label (j : Fin m) : Lattice m := axis j - axis j.rev

private lemma label_injective : Function.Injective (label (m := m)) := by
  intro i j hij
  have h := congrArg (fun a : Lattice m => dotProduct a (fun l => (l.val : ℤ))) hij
  simp only [label,axis,sub_dotProduct,single_dotProduct,one_mul,Fin.val_rev] at h
  apply Fin.ext
  omega

private lemma halves (f : Lattice m → ℂˣ) (h0 : f 0 = 1) (hi : ∀ a, f (-a) = (f a)⁻¹) :
    ∃ t : Fin m → Additive ℂˣ, (∀ j, t j.rev = -t j) ∧
      ∀ j, (t j - t j.rev).toMul = f (label j) := by
  have root (j : Fin m) : ∃ u : Additive ℂˣ, u.toMul ^ 2 = f (label j) := by
    obtain ⟨z,hz⟩ := IsAlgClosed.exists_pow_nat_eq (f (label j) : ℂ) (show 0 < 2 by decide)
    have hn : z ≠ 0 := fun h => (f (label j)).ne_zero (by rw [← hz,h]; norm_num)
    exact ⟨.ofMul (Units.mk0 z hn),Units.ext hz⟩
  choose u hu using root
  let t (j : Fin m) := if j < j.rev then u j else if j.rev < j then -u j.rev else 0
  have ht (j : Fin m) : t j.rev = -t j := by
    rcases lt_trichotomy j j.rev with h | h | h
    · simp [t,h,not_lt_of_ge h.le]
    · simp [t,← h]
    · simp [t,h,not_lt_of_ge h.le]
  refine ⟨t,ht,?_⟩
  intro j
  rw [ht,sub_neg_eq_add,toMul_add,← pow_two]
  rcases lt_trichotomy j j.rev with h | h | h
  · rw [show t j = u j by simp [t,h],hu]
  · simp [t,label,← h,h0]
  · rw [show t j = -u j.rev by simp [t,h,not_lt_of_ge h.le],toMul_neg,inv_pow,hu,
      show label j.rev = -label j by simp [label],hi,inv_inv]

private lemma outside (A B : ComplexGL m) (hd : A.val.det = 1)
    (h : A.val.transpose * B.val * A.val = B.val) :
    ∃ t : Fin m → Additive ℂˣ, (∀ j, t j.rev = -t j) ∧
      IndexedDiagonal A (fun j : Fin m => ((t j - t j.rev).toMul : ℂ)) := by
  have hp : A.val.charpoly = A.inv.charpoly := by
    rw [← charpoly_transpose,adjoint_eq h,Units.val_mul,Units.val_mul,
      GeneralLinearGroup.coe_inv B,charpoly_units_conj]
    rfl
  let I := Finset.univ.image (label (m := m))
  have hc : I.card = m := by rw [Finset.card_image_of_injective _ label_injective]; simp
  have hn : ∀ a ∈ I, -a ∈ I := by
    intro a ha
    obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
    exact Finset.mem_image.mpr ⟨j.rev,Finset.mem_univ _,by simp [label]⟩
  let e : Fin m ≃ ↥I := Equiv.ofBijective
    (fun j => ⟨label j,Finset.mem_image_of_mem _ (Finset.mem_univ _)⟩)
    ⟨fun _ _ h => label_injective (congrArg Subtype.val h),by
      rintro ⟨a,ha⟩
      obtain ⟨j,_,rfl⟩ := Finset.mem_image.mp ha
      exact ⟨j,rfl⟩⟩
  obtain ⟨f,h0,hi,g,C,U,hC,hU,hdg⟩ := classicalResidualDiagonal A hd hp I hc hn
  obtain ⟨t,ht,he⟩ := halves f h0 hi
  refine ⟨t,ht,g.trans e.symm,C,U,hC,hU,?_⟩
  intro j
  simp only [hdg,he,Equiv.trans_apply]
  change _ = (f (e (e.symm (g j))).val : ℂ)
  rw [Equiv.apply_symm_apply]

end UnitaryBlocks
open UnitaryBlocks

theorem unitaryResidualTorus : UnitaryResidualTorusStatement.{u} := by
  intro p hp F D q hq m ψ φ₀ φ hφ he x s hs
  by_cases hx : x ∈ sub F D
  · obtain ⟨B,hB,_⟩ := unitaryResidualParity F D q hq m ψ φ₀ φ hφ he s.val⁻¹
      (fun h => hs ((weilSubgroup F D).inv_mem_iff.mp h))
    obtain ⟨t,ht,hy⟩ := paired φ₀ (inside F D x hx,1)
    refine ⟨t,fun _ hc => ⟨ht,hy _ B ?_⟩,fun hn => (hn hx).elim⟩
    apply hB
    change s.val * x.val * s.val⁻¹ = (s.val⁻¹)⁻¹ * x.val * s.val⁻¹
    rw [inv_inv]
  · obtain ⟨B,hB,hsq⟩ := unitaryResidualParity F D q hq m ψ φ₀ φ hφ he x.val hx
    by_cases h₂ : x ^ 2 ∈ sub F D
    · let z := inside F D (x ^ 2) h₂
      have hz : z.val = x.val⁻¹ * z.val * x.val := by
        change x.val ^ 2 = x.val⁻¹ * x.val ^ 2 * x.val
        group
      obtain ⟨t,ht,hd⟩ := outside (φ₀.val (z,1)) B (hsq h₂).2 (hB z z hz 1)
      exact ⟨t,fun h => (hx h).elim,fun _ => ⟨ht,fun _ => hd⟩⟩
    · exact ⟨0,fun h => (hx h).elim,fun _ => ⟨fun _ => by simp,fun h => (h₂ h).elim⟩⟩

end Langlands.Endoscopy.GenericIntertwining

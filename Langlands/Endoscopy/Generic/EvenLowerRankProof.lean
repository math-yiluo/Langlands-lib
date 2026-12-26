import Langlands.Endoscopy.Generic.EvenLowerRank
import Langlands.Endoscopy.Generic.SkewDropProof
import Langlands.Endoscopy.Tempered.LieDimensionProof
import Langlands.Endoscopy.Classical.EvenOrthogonalGeometry

/-! # Counting the independent entries in even orthogonal type -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open EvenOrthogonal Module
open scoped _root_.Matrix
namespace EvenLowerRank
variable {F : Type} [Field F] (m : ℕ) (d : Fˣ)

theorem gram_symm : (gram m d)ᵀ = gram m d := by
  ext i j
  have h := (form m d).conj_swap (Pi.single i 1) (Pi.single j 1)
  rw [Units.val_one, Int.cast_one, one_mul] at h
  exact h

variable [CharZero F]

theorem gram_unit : IsUnit (gram m d) := by
  rw [Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero]
  intro h
  have hd := signed_det_gram m d
  rw [h,mul_zero] at hd
  exact (mul_ne_zero (by norm_num : (4 : F) ≠ 0) d.ne_zero) hd.symm

private abbrev I := Index m
private abbrev V := lieSpace m d

omit [CharZero F] in
private def pack (e : I m ≃ Fin (Fintype.card (I m))) :
    V m d × V m d × (I m → F) →ₗ[F] Matrix (I m) (I m) F where
  toFun p := Matrix.of fun i j =>
    if e i < e j then (gram m d * p.1.val) i j
    else if e j < e i then (gram m d * p.2.1.val) j i else p.2.2 i
  map_add' x y := by
    ext i j
    simp [Matrix.mul_add]
    split_ifs <;> rfl
  map_smul' c x := by
    ext i j
    simp

private theorem zero_of_upper (e : I m ≃ Fin (Fintype.card (I m))) (x : V m d)
    (h : ∀ i j, e i < e j → (gram m d * x.val) i j = 0) : x = 0 := by
  have hs : (gram m d * x.val)ᵀ = -(gram m d * x.val) := by
    rw [Matrix.transpose_mul, gram_symm]
    exact eq_neg_of_add_eq_zero_left x.property
  apply Subtype.ext
  apply (gram_unit m d).mul_right_inj.mp
  change gram m d * x.val = gram m d * 0
  rw [mul_zero]
  ext i j
  rcases lt_trichotomy (e i) (e j) with lt|eq|gt
  · exact h i j lt
  · obtain rfl := e.injective eq
    have he := congrArg (fun A => A i i) hs
    have hz : (2 : F) * (gram m d * x.val) i i = 0 := by
      rw [two_mul]
      exact eq_neg_iff_add_eq_zero.mp he
    exact (mul_eq_zero.mp hz).resolve_left two_ne_zero
  · have he := congrArg (fun A => A i j) hs
    exact neg_eq_zero.mp (he.symm.trans (h j i gt))

theorem dimension : finrank F (lieSpace m d) = (m + 1) * (2 * m + 1) := by
  let e := Fintype.equivFin (I m)
  have hi : Function.Injective (pack m d e) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    rintro ⟨x,y,z⟩ h
    have h0 (i j) := congrArg (fun A => A i j) h
    refine Prod.mk_eq_zero.mpr ⟨zero_of_upper m d e x ?_,Prod.mk_eq_zero.mpr
      ⟨zero_of_upper m d e y ?_,?_⟩⟩
    · intro i j hij
      simpa [pack,hij] using h0 i j
    · intro i j hij
      simpa [pack,hij,not_lt.mpr hij.le] using h0 j i
    · ext i
      simpa [pack] using h0 i i
  have hu := LinearMap.finrank_le_finrank_of_injective hi
  have hc : Fintype.card (I m) = 2 * (m + 1) := by simp [I,Index,Half,two_mul]
  rw [finrank_prod, finrank_prod, finrank_fintype_fun_eq_card, finrank_matrix,
    finrank_self, mul_one, hc] at hu
  unfold V at hu
  nlinarith [(Tempered.lieDimension F).2.2.1 m d]

end EvenLowerRank

theorem evenLowerRank : EvenLowerRankStatement := by
  intro F _ _ m d x hx
  have hc : Fintype.card (Index m) = 2 * (m + 1) := by simp [Index,Half,two_mul]
  have hs := skewDrop (gram m d) (lieSpace m d) (EvenLowerRank.gram_unit m d)
    (EvenLowerRank.gram_symm m d) (fun _ => Iff.rfl) x (2*m) (by omega) hx
  have hr := ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
    (lieSpace m d).subtype).finrank_range_add_finrank_ker
  rw [EvenLowerRank.dimension m d] at hr
  nlinarith

end Langlands.Endoscopy.Generic

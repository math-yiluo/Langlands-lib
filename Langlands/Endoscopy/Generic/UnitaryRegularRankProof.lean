import Langlands.Endoscopy.Generic.UnitaryRegularRank
import Langlands.Endoscopy.Generic.UnitaryLowerRankProof

/-! # Cyclic strings, centralizer evaluation and unitary scalar extension -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Module _root_.Matrix
open scoped _root_.Matrix
namespace NilpotentString
variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]

/-- The Cayley-Hamilton bound on the length. -/
theorem power {X : Matrix ι ι F} (h : IsNilpotent X) : X ^ Fintype.card ι = 0 := by
  have hc := sub_eq_zero.mp (Matrix.isNilpotent_charpoly_sub_pow_of_isNilpotent h).eq_zero
  simpa only [hc, map_pow, Polynomial.aeval_X] using X.aeval_self_charpoly

/-- Choose a vector whose string has the full nilpotence index. -/
theorem chain {X : Matrix ι ι F} {d : ℕ} (he : X ^ d = 0) (hne : X ^ (d - 1) ≠ 0) :
    ∃ v : ι → F, LinearIndependent F (fun i : Fin d => X ^ i.val *ᵥ v) := by
  obtain ⟨v,hv⟩ : ∃ v : ι → F, X ^ (d - 1) *ᵥ v ≠ 0 := by
    by_contra! hz
    apply hne
    ext i j
    simpa using congrFun (hz (Pi.single j 1)) i
  refine ⟨v, Fintype.linearIndependent_iff.mpr ?_⟩
  intro c hc j
  induction j using WellFoundedLT.induction with
  | ind j ih =>
    have hh := congrArg (fun z => X ^ (d - 1 - j.val) *ᵥ z) hc
    simp only [mulVec_sum, mulVec_smul, mulVec_mulVec, ← pow_add, mulVec_zero] at hh
    rw [Finset.sum_eq_single_of_mem j (Finset.mem_univ _)] at hh
    · rw [show d - 1 - j.val + j.val = d - 1 by omega] at hh
      exact (smul_eq_zero.mp hh).resolve_right hv
    · intro i _ hi
      rcases lt_or_gt_of_ne hi with hl|hl
      · rw [ih i hl, zero_smul]
      · rw [pow_eq_zero_of_le (show d ≤ d - 1 - j.val + i.val by omega) he,
          Matrix.zero_mulVec, smul_zero]

/-- Evaluation of matrices at a fixed vector. -/
def eval (v : ι → F) : Matrix ι ι F →ₗ[F] (ι → F) where
  toFun A := A *ᵥ v
  map_add' _ _ := Matrix.add_mulVec _ _ _
  map_smul' _ _ := Matrix.smul_mulVec _ _ _

/-- A matrix commuting with `X` and killing `v` kills an independent string of `v`. -/
theorem ker_bound (X Y : Matrix ι ι F) (v : ι → F) (d : ℕ)
    (hi : LinearIndependent F (fun i : Fin d => X ^ i.val *ᵥ v))
    (hc : Commute X Y) (hv : Y *ᵥ v = 0) : d ≤ finrank F (LinearMap.ker Y.mulVecLin) := by
  let b := fun i : Fin d => X ^ i.val *ᵥ v
  have h : Submodule.span F (Set.range b) ≤ LinearMap.ker Y.mulVecLin := by
    refine Submodule.span_le.mpr ?_
    rintro _ ⟨i,rfl⟩
    change Y *ᵥ (X ^ i.val *ᵥ v) = 0
    rw [Matrix.mulVec_mulVec, (hc.symm.pow_right i.val).eq, ← Matrix.mulVec_mulVec,
      hv, Matrix.mulVec_zero]
  have hh := Submodule.finrank_mono h
  rwa [finrank_span_eq_card hi, Fintype.card_fin] at hh

/-- A nilpotent matrix of full index has centralizer of dimension the size. -/
theorem full (X : Matrix ι ι F) (hx : IsNilpotent X) (hne : X ^ (Fintype.card ι - 1) ≠ 0) :
    finrank F (LinearMap.ker (LinearMap.mulLeft F X - LinearMap.mulRight F X)) = Fintype.card ι := by
  obtain ⟨v,hv⟩ := chain (power hx) hne
  let D := LinearMap.mulLeft F X - LinearMap.mulRight F X
  let P : Fin (Fintype.card ι) → D.ker := fun i => ⟨X ^ i.val, by
    change X * X ^ i.val - X ^ i.val * X = 0
    rw [← pow_succ, ← pow_succ', sub_self]⟩
  have hh : LinearIndependent F P := LinearIndependent.of_comp ((eval v).comp D.ker.subtype) hv
  have hl := hh.fintype_card_le_finrank
  rw [Fintype.card_fin] at hl
  refine le_antisymm ?_ hl
  have hi : Function.Injective ((eval v).comp D.ker.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    have hc : Commute X y.val := sub_eq_zero.mp (LinearMap.mem_ker.mp y.property)
    have hk := ker_bound X y.val v _ hv hc hy
    have htop := Submodule.eq_top_of_finrank_eq (show finrank F (LinearMap.ker y.val.mulVecLin) =
        finrank F (ι → F) from le_antisymm (Submodule.finrank_le _) (by simpa using hk))
    apply Subtype.ext
    exact Matrix.toLinAlgEquiv'.injective ((LinearMap.ker_eq_top.mp htop).trans (map_zero _).symm)
  simpa using LinearMap.finrank_le_finrank_of_injective hi

end NilpotentString

open UnitaryRegular Tempered.TraceCartan UnitaryLowerRank
namespace UnitaryRegularRank
variable {F : Type} [Field F] [CharZero F] (a : Fˣ) [Fact (¬ IsSquare (a : F))] (n : ℕ)

-- Use the same scalar extension map as in UnitaryLowerRankProof,
-- now on a centralizer instead of the commutator image.
private def combine (S : Submodule F (Mat a n)) : S × S →ₗ[F] Mat a n where
  toFun p := p.1.val + (⟨0,1⟩ : Extension a) • p.2.val
  map_add' p q := by simp [smul_add, add_add_add_comm]
  map_smul' c p := by simp [smul_add, smul_comm c]

private theorem inj (S : Submodule F (Mat a n)) (hs : S ≤ lieSpace a n) :
    Function.Injective (combine a n S) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  rintro ⟨u,v⟩ h
  let τ : Extension a := ⟨0,1⟩
  have hτ : τ ≠ 0 := fun hz => one_ne_zero (congrArg QuadraticAlgebra.im hz : (1 : F) = 0)
  have ht : star τ = -τ := by ext <;> simp [τ]
  change u.val + τ • v.val = 0 at h
  have hu : u.valᴴ * J a n = -(J a n * u.val) := eq_neg_of_add_eq_zero_left (hs u.property)
  have hv : v.valᴴ * J a n = -(J a n * v.val) := eq_neg_of_add_eq_zero_left (hs v.property)
  rw [eq_neg_of_add_eq_zero_left h, Matrix.conjTranspose_neg, Matrix.conjTranspose_smul, ht,
    neg_smul, neg_neg, Matrix.smul_mul, hv, mul_neg, Matrix.mul_smul, neg_neg, smul_neg] at hu
  have hz : (2 : Extension a) • (τ • (J a n * v.val)) = 0 := by
    rw [two_smul]
    exact eq_neg_iff_add_eq_zero.mp hu.symm
  rw [smul_eq_zero, smul_eq_zero] at hz
  have h0 : v.val = 0 := (gram_unit a n).mul_right_inj.mp
    (((hz.resolve_left two_ne_zero).resolve_left hτ).trans (mul_zero _).symm)
  rw [h0,smul_zero,add_zero] at h
  exact Prod.mk_eq_zero.mpr ⟨Subtype.ext h,Subtype.ext h0⟩

/-- The rational centralizer is at most as large as the full centralizer over
`Extension a`. -/
theorem ker_le (x : lieSpace a n) :
    finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp (lieSpace a n).subtype)) ≤
    finrank (Extension a) (LinearMap.ker
      (LinearMap.mulLeft (Extension a) x.val - LinearMap.mulRight (Extension a) x.val)) := by
  let V := lieSpace a n
  let D := (LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype
  let S := D.ker.map V.subtype
  let R := LinearMap.ker (LinearMap.mulLeft (Extension a) x.val - LinearMap.mulRight (Extension a) x.val)
  have hs : S ≤ V := by
    rintro _ ⟨y,_,rfl⟩
    exact y.property
  have hr (u : S) : u.val ∈ R := by
    obtain ⟨y,hy,he⟩ := u.property
    rw [← he]
    exact hy
  have hm (p : S × S) : combine a n S p ∈ R.restrictScalars F :=
    R.add_mem (hr p.1) (R.smul_mem (⟨0,1⟩ : Extension a) (hr p.2))
  have hi : Function.Injective ((combine a n S).codRestrict (R.restrictScalars F) hm) :=
    fun _ _ h => inj a n S hs (congrArg Subtype.val h)
  have hle := LinearMap.finrank_le_finrank_of_injective hi
  rw [finrank_prod] at hle
  change finrank F S + finrank F S ≤ finrank F R at hle
  rw [← Module.finrank_mul_finrank F (Extension a) R, QuadraticAlgebra.finrank_eq_two] at hle
  change finrank F D.ker ≤ finrank (Extension a) R
  rw [← Submodule.finrank_map_subtype_eq V]
  change finrank F S ≤ _
  omega

end UnitaryRegularRank

theorem unitaryRegularRank : UnitaryRegularRankStatement := by
  intro F _ _ a _ n x hn hx
  constructor
  · intro h hz
    exact (unitaryLowerRank F a n x hn hz).ne h
  intro hne
  have hk := UnitaryRegularRank.ker_le a n x
  have hr := UnitaryLowerRank.rank_le a n x
  have hd := ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
    (lieSpace a n).subtype).finrank_range_add_finrank_ker
  rw [UnitaryLowerRank.dimension] at hd
  have he := (LinearMap.mulLeft (Extension a) x.val - LinearMap.mulRight (Extension a) x.val).finrank_range_add_finrank_ker
  have hf := NilpotentString.full x.val hx (by simpa using hne)
  rw [hf, Fintype.card_fin, finrank_matrix, Fintype.card_fin, finrank_self, mul_one] at he
  rw [hf,Fintype.card_fin] at hk
  rw [Nat.mul_sub, mul_one]
  omega

end Langlands.Endoscopy.Generic

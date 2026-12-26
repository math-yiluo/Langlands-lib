import Langlands.Endoscopy.Generic.SkewRank
import Langlands.Endoscopy.Generic.SkewTripleProof
import Langlands.Endoscopy.Generic.Sl2KernelProof
import Langlands.Endoscopy.Generic.WeightPairsProof
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Matrix.Basis
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-! # A weight-pair bound for skew nilpotent centralizers -/

noncomputable section
namespace Langlands.Endoscopy.Generic
namespace SkewRank
open Matrix Module
variable {F : Type} [Field F] [CharZero F] {ι : Type} [Fintype ι] [DecidableEq ι]

theorem diagonalize (e h f : Matrix ι ι F) (he : IsNilpotent e)
    (hef : e * f - f * e = h) (hhe : h * e - e * h = (2 : F) • e)
    (hhf : h * f - f * h = -((2 : F) • f)) (hne : 1 < finrank F (LinearMap.ker e.mulVecLin)) :
    ∃ (P : (Matrix ι ι F)ˣ) (w : ι → ℤ), h * P.val = P.val * diagonal (fun i => (w i : F)) ∧
      (∀ j : ℤ, ∃ t : Fin (finrank F (Module.End.eigenspace h.mulVecLin (j : F))) ↪ ι, ∀ i, w (t i) = j) ∧
      ∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1) := by
  let L : Matrix ι ι F ≃ₐ[F] Module.End F (ι → F) := Matrix.toLinAlgEquiv'
  have hn : IsNilpotent (L e) := he.map L
  have h₁ : L e * L f - L f * L e = L h := by rw [← map_mul, ← map_mul, ← map_sub, hef]
  have h₂ : L h * L e - L e * L h = (2 : F) • L e := by
    rw [← map_mul, ← map_mul, ← map_sub, hhe, map_smul]
  have h₃ : L h * L f - L f * L h = -((2 : F) • L f) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, map_neg, map_smul]
  let W := fun i : ℤ => (L h).eigenspace (i : F)
  obtain ⟨ht,hi,_⟩ := sl2Weights (L e) (L h) (L f) hn h₁ h₂ h₃
  have hd : DirectSum.IsInternal W := DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top hi ht
  let d (i : ℤ) := finrank F (W i)
  let I := Σ i : ℤ, Fin (d i)
  let bases := fun i => Module.finBasis F (W i)
  let B : Basis I F (ι → F) := hd.collectedBasis bases
  let A := Pi.basisFun F ι
  let s := B.indexEquiv A
  let C := B.reindex s
  let w (i : ι) := (s.symm i).1
  let P : (Matrix ι ι F)ˣ := ⟨A.toMatrix C, C.toMatrix A,
    A.toMatrix_mul_toMatrix_flip C, C.toMatrix_mul_toMatrix_flip A⟩
  refine ⟨P,w,?_,?_,?_⟩
  · have hP (i j) : P.val i j = C j i := by simp [P,A,Basis.toMatrix_apply]
    ext i j
    have hj : C j ∈ W (w j) := by
      rw [show C j = B (s.symm j) by simp [C]]
      exact hd.collectedBasis_mem bases _
    have heig : h *ᵥ C j = (w j : F) • C j := Module.End.mem_eigenspace_iff.mp hj
    rw [Matrix.mul_diagonal]
    simpa [Matrix.mul_apply, Matrix.mulVec, dotProduct, hP, mul_comm] using congrFun heig i
  · intro j
    let t : Fin (d j) ↪ ι := ⟨fun i => s ⟨j,i⟩, fun _ _ hij =>
      eq_of_heq (Sigma.mk.inj (s.injective hij)).2⟩
    refine ⟨t,fun i => ?_⟩
    change (s.symm (s ⟨j,i⟩)).1 = j
    rw [s.symm_apply_apply]
  · have dk : finrank F (LinearMap.ker e.mulVecLin) = d 0 + d 1 :=
      sl2Kernel (L e) (L h) (L f) hn h₁ h₂ h₃
    have hcard : 1 < Fintype.card (Fin (d 0) ⊕ Fin (d 1)) := by simpa [dk] using hne
    obtain ⟨a,b,hab⟩ := Fintype.one_lt_card_iff.mp hcard
    let t : Fin (d 0) ⊕ Fin (d 1) → I := Sum.elim (fun i => ⟨0,i⟩) (fun i => ⟨1,i⟩)
    have ht' : Function.Injective t := by
      intro i j hij
      cases i <;> cases j
      · exact congrArg Sum.inl (eq_of_heq (Sigma.mk.inj hij).2)
      · exact False.elim (zero_ne_one (α := ℤ) (congrArg Sigma.fst hij))
      · exact False.elim (one_ne_zero (α := ℤ) (congrArg Sigma.fst hij))
      · exact congrArg Sum.inr (eq_of_heq (Sigma.mk.inj hij).2)
    have hw (i) : w (s (t i)) = 0 ∨ w (s (t i)) = 1 := by cases i <;> simp [w,t]
    exact ⟨_,_, (s.injective.comp ht').ne hab, hw a, hw b⟩

private theorem opposite (b h P : Matrix ι ι F) (w : ι → ℤ)
    (hu : IsUnit (Pᵀ * b * P)) (hh : hᵀ * b + b * h = 0)
    (hp : h * P = P * diagonal (fun i => (w i : F))) (i : ι) :
    ∃ j, w i + w j = 0 := by
  let D := diagonal (fun i => (w i : F))
  let B := Pᵀ * b * P
  have hp' : D * Pᵀ = Pᵀ * hᵀ := by
    simpa [D] using congrArg Matrix.transpose hp.symm
  have hB : D * B + B * D = 0 := by
    have ht := congrArg (fun z => Pᵀ * z * P) hh
    simp only [mul_add, add_mul, mul_zero, zero_mul, mul_assoc] at ht
    unfold B
    rw [← mul_assoc, ← mul_assoc, hp', mul_assoc, mul_assoc, mul_assoc, mul_assoc, ← hp]
    exact ht
  obtain ⟨U,hU⟩ := hu
  have hi : (B * (U⁻¹).val) i i = 1 := by
    have heq : B = U.val := hU.symm
    rw [heq, Units.mul_inv, one_apply_eq]
  obtain ⟨j,hj⟩ : ∃ j, B i j ≠ 0 := by
    by_contra! h
    simp [Matrix.mul_apply,h] at hi
  refine ⟨j, Int.cast_injective (α := F) ?_⟩
  have hentry := congrArg (fun M : Matrix ι ι F => M i j) hB
  simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.zero_apply] at hentry
  rw [Int.cast_add, Int.cast_zero]
  apply (mul_eq_zero.mp (show ((w i : F) + w j) * B i j = 0 from ?_)).resolve_right hj
  rw [add_mul, mul_comm (w j : F), hentry]

omit [CharZero F] in
private theorem tensor (b h P : Matrix ι ι F) (w : ι → ℤ) (ε : F)
    (hs : bᵀ = ε • b) (he : ε = 1 ∨ ε = -1) (hh : hᵀ * b + b * h = 0)
    (hp : h * P = P * diagonal (fun i => (w i : F))) (i j : ι) :
    let K : Matrix ι ι F := single i j 1 - ε • single j i 1
    let Y := P * K * (Pᵀ * b)
    Yᵀ * b + b * Y = 0 ∧ h * Y - Y * h = ((w i + w j : ℤ) : F) • Y := by
  intro K Y
  constructor
  · have ht : ε • Kᵀ = -K := by
      rcases he with rfl|rfl <;> simp [K, transpose_single, sub_eq_add_neg, add_comm]
    simp only [Y, transpose_mul, transpose_transpose, hs, smul_mul_assoc, mul_assoc]
    rw [← mul_smul_comm, ← mul_smul_comm, ← smul_mul_assoc, ht, neg_mul, mul_neg,
      mul_neg, neg_add_cancel]
  · let D := diagonal (fun i => (w i : F))
    have hp' : D * Pᵀ = Pᵀ * hᵀ := by simpa [D] using congrArg Matrix.transpose hp.symm
    have hk : D * K + K * D = ((w i + w j : ℤ) : F) • K := by
      ext a c
      simp only [D, Matrix.add_apply, diagonal_mul, mul_diagonal, Matrix.smul_apply, smul_eq_mul, Int.cast_add]
      rw [mul_comm (K a c), ← add_mul]
      by_cases hij : i = a ∧ j = c
      · rw [hij.1, hij.2]
      by_cases hji : j = a ∧ i = c
      · rw [hji.1, hji.2, add_comm]
      simp [K, hij, hji]
    have hQ : (Pᵀ * b) * h = -(D * (Pᵀ * b)) := by
      rw [mul_assoc, (eq_neg_of_add_eq_zero_right hh), mul_neg, ← mul_assoc, ← hp', mul_assoc]
    have ht := congrArg (fun z => P * z * (Pᵀ * b)) hk
    simp only [mul_add, add_mul, mul_smul_comm, smul_mul_assoc, mul_assoc] at ht
    unfold Y
    rw [← mul_assoc h, ← mul_assoc h P K, hp, mul_assoc (P * K) (Pᵀ * b) h, hQ,
      mul_neg, sub_neg_eq_add]
    simpa only [mul_assoc] using ht

attribute [local instance 100] LieRing.ofAssociativeRing

private theorem adjoint {M : Type} [Ring M] [Algebra F M] [FiniteDimensional F M]
    (A : LieSubalgebra F M) (x h f : A) (hx : IsNilpotent x.val)
    (hxf : ⁅x,f⁆ = h) (hhx : ⁅h,x⁆ = (2 : F) • x) (hhf : ⁅h,f⁆ = -((2 : F) • f)) :
    let W := fun j : ℤ => (LieAlgebra.ad F A h).eigenspace (j : F)
    finrank F (W 0 ⊔ W 1 : Submodule F A) ≤ finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp A.toSubmodule.subtype)) := by
  intro W
  let D := LieAlgebra.ad F A
  have hn : IsNilpotent (D x) :=
    A.isNilpotent_ad_of_isNilpotent_ad (LieAlgebra.ad_nilpotent_of_nilpotent hx)
  have h₁ : D x * D f - D f * D x = D h := by
    rw [← Ring.lie_def, ← D.map_lie, hxf]
  have h₂ : D h * D x - D x * D h = (2 : F) • D x := by
    rw [← Ring.lie_def, ← D.map_lie, hhx, map_smul]
  have h₃ : D h * D f - D f * D h = -((2 : F) • D f) := by
    rw [← Ring.lie_def, ← D.map_lie, hhf, map_neg, map_smul]
  have hker : LinearMap.ker ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp
      A.toSubmodule.subtype) = LinearMap.ker (D x) := by
    ext y
    rw [LinearMap.mem_ker, LinearMap.mem_ker]
    exact ⟨fun hy => Subtype.ext hy, fun hy => congrArg Subtype.val hy⟩
  rw [hker]
  refine le_of_le_of_eq ?_ (sl2Kernel (D x) (D h) (D f) hn h₁ h₂ h₃).symm
  exact le_of_le_of_eq (Nat.le_add_right _ _) ((W 0).finrank_sup_add_finrank_inf_eq (W 1))

omit [CharZero F] in
private def skewLie (b : Matrix ι ι F) (V : Submodule F (Matrix ι ι F))
    (hv : ∀ y, y ∈ V ↔ yᵀ * b + b * y = 0) : LieSubalgebra F (Matrix ι ι F) where
  toSubmodule := V
  lie_mem' := by
    intro x y hx hy
    have hx' := eq_neg_of_add_eq_zero_left ((hv _).mp hx)
    have hy' := eq_neg_of_add_eq_zero_left ((hv _).mp hy)
    apply (hv _).mpr
    rw [Ring.lie_def, transpose_sub, transpose_mul, transpose_mul, sub_mul,
      mul_assoc, mul_assoc, hx', hy', mul_neg, mul_neg, ← mul_assoc, ← mul_assoc, hx', hy',
      neg_mul, neg_mul, neg_neg, neg_neg, mul_assoc, mul_assoc, mul_sub]
    abel

theorem weights (b : Matrix ι ι F) (V : Submodule F (Matrix ι ι F))
    (hb : IsUnit b) (hv : ∀ y, y ∈ V ↔ yᵀ * b + b * y = 0)
    (ε : F) (hs : bᵀ = ε • b) (he : ε = 1 ∨ ε = -1) (x : V) (hx : IsNilpotent x.val)
    (hne : 1 < finrank F (LinearMap.ker x.val.mulVecLin)) (h f : Matrix ι ι F)
    (hh : hᵀ * b + b * h = 0) (hf : fᵀ * b + b * f = 0)
    (hxf : x.val * f - f * x.val = h) (hhx : h * x.val - x.val * h = (2 : F) • x.val)
    (hhf : h * f - f * h = -((2 : F) • f)) :
    let c := finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype))
    ∃ w : ι → ℤ, (∀ i, ∃ j, w i + w j = 0) ∧
      (∃ a b, a ≠ b ∧ (w a = 0 ∨ w a = 1) ∧ (w b = 0 ∨ w b = 1)) ∧
      (∀ j : ℤ, ∃ t : Fin (finrank F (Module.End.eigenspace h.mulVecLin (j : F))) ↪ ι, ∀ i, w (t i) = j) ∧
      ∀ [Fintype {p : ι × ι // WeightPairs.Good ε w p.1 p.2}],
        Fintype.card {p : ι × ι // WeightPairs.Good ε w p.1 p.2} ≤ 2 * c := by
  intro c
  let A := skewLie b V hv
  let H : A := ⟨h, (hv _).mpr hh⟩
  let L : A := ⟨f, (hv _).mpr hf⟩
  let W := fun j : ℤ => (LieAlgebra.ad F A H).eigenspace (j : F)
  let S := W 0 ⊔ W 1
  have hc : finrank F S ≤ c := adjoint A x H L hx (Subtype.ext hxf) (Subtype.ext hhx)
    (Subtype.ext hhf)
  obtain ⟨P,w,hp,hidx,small⟩ := diagonalize x.val h f hx hxf hhx hhf hne
  have hQ : IsUnit (P.valᵀ * b) := ((isUnit_transpose _).mpr P.isUnit).mul hb
  have opp := opposite b h P.val w (hQ.mul P.isUnit) hh hp
  let T : S →ₗ[F] Matrix ι ι F := (LinearMap.mulLeft F (P⁻¹).val).comp
    ((LinearMap.mulRight F (hQ.unit⁻¹).val).comp (A.toSubmodule.subtype.comp S.subtype))
  have hr (i j : ι) (hij : w i + w j = 0 ∨ w i + w j = 1) :
      single i j 1 - ε • single j i 1 ∈ LinearMap.range T := by
    let K : Matrix ι ι F := single i j 1 - ε • single j i 1
    let Y := P.val * K * (P.valᵀ * b)
    obtain ⟨hy,hw⟩ := tensor b h P.val w ε hs he hh hp i j
    let y : A := ⟨Y,(hv _).mpr hy⟩
    have hym : y ∈ W (w i + w j) := Module.End.mem_eigenspace_iff.mpr (Subtype.ext hw)
    have hys : y ∈ S := by
      rcases hij with e|e <;> rw [e] at hym
      · exact Submodule.mem_sup_left hym
      · exact Submodule.mem_sup_right hym
    refine ⟨⟨y,hys⟩,?_⟩
    change (P⁻¹).val * (P.val * K * (P.valᵀ * b) * (hQ.unit⁻¹).val) = K
    rw [mul_assoc (P.val * K), hQ.mul_val_inv, mul_one, Units.inv_mul_cancel_left]
  refine ⟨w,opp,small,hidx,fun {_} => ?_⟩
  exact (WeightPairs.bound T ε w hr).trans (Nat.mul_le_mul_left 2 hc)

private theorem estimate (b : Matrix ι ι F) (V : Submodule F (Matrix ι ι F))
    (hb : IsUnit b) (hv : ∀ y, y ∈ V ↔ yᵀ * b + b * y = 0)
    (ε : F) (hs : bᵀ = ε • b) (he : ε = 1 ∨ ε = -1) (x : V) (hx : IsNilpotent x.val)
    (hne : 1 < finrank F (LinearMap.ker x.val.mulVecLin)) (h f : Matrix ι ι F)
    (hh : hᵀ * b + b * h = 0) (hf : fᵀ * b + b * f = 0)
    (hxf : x.val * f - f * x.val = h) (hhx : h * x.val - x.val * h = (2 : F) • x.val)
    (hhf : h * f - f * h = -((2 : F) • f)) :
    let c := finrank F (LinearMap.ker
      ((LinearMap.mulLeft F x.val - LinearMap.mulRight F x.val).comp V.subtype))
    Fintype.card ι ≤ 2 * c ∧ (ε = -1 → Fintype.card ι < 2 * c) := by
  classical
  obtain ⟨w,opp,small,_,hbnd⟩ := weights b V hb hv ε hs he x hx hne h f hh hf hxf hhx hhf
  obtain ⟨hle,hlt⟩ := WeightPairs.count ε w opp small
  exact ⟨hle.trans hbnd,fun hε => (hlt hε).trans_le hbnd⟩

end SkewRank
open Matrix Module SkewRank

/-- The defining and adjoint actions of a skew triple control the
centralizer through the same two weights. -/
theorem skewRank : SkewRankStatement := by
  intro F _ _ ι _ _ b V hb hs hv x hx hne c
  let σ := (Matrix.transposeLinearEquiv ι ι F F).toLinearMap
  let tr := Matrix.traceLinearMap ι F F
  have htr (a : Matrix ι ι F) (h : ∀ c : Matrix ι ι F, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  obtain ⟨h,f,hh,hf,_,hxf,hhx,hhf⟩ := skewTriple b σ tr hb Matrix.transpose_mul
    Matrix.transpose_transpose hs Matrix.trace_mul_comm
    (fun _ u => (Matrix.isNilpotent_trace_of_isNilpotent u).eq_zero) htr x.val hx
    ((hv _).mp x.property)
  by_cases e : bᵀ = -b
  · obtain ⟨hle,hlt⟩ := estimate b V hb hv (-1) (by simpa using e) (Or.inr rfl)
      x hx hne h f hh hf hxf hhx hhf
    exact ⟨hle, fun _ => hlt rfl⟩
  · have hle := estimate b V hb hv 1 (by simpa using hs.resolve_right e) (Or.inl rfl)
      x hx hne h f hh hf hxf hhx hhf
    exact ⟨hle.1, fun he => (e he).elim⟩

end Langlands.Endoscopy.Generic

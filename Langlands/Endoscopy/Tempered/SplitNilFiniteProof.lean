import Langlands.Endoscopy.Tempered.SplitNilFiniteStatement
import Langlands.Endoscopy.Tempered.StringFrameProof
import Langlands.Endoscopy.Generic.SkewTripleProof
import Langlands.Endoscopy.Classical.SplitBCIwasawaProof
import Langlands.GaloisCohomology.Local.Arithmetic.Powers
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.BilinearForm

/-! # Finite matrix data for rational nilpotent conjugacy -/

noncomputable section
namespace Langlands.Endoscopy
open _root_.Matrix Module
namespace Tempered.NilFrame

theorem entries (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] :
    ∃ A : Set F, A.Finite ∧ 0 ∈ A ∧ 1 ∈ A ∧ (∀ x ∈ A, -x ∈ A) ∧
      ∀ x : F, x ≠ 0 → ∃ t : F, t ≠ 0 ∧ t * (t * x) ∈ A := by
  let H := (powMonoidHom 2 : Fˣ →* Fˣ).range
  have : Finite (Fˣ ⧸ H) := GaloisCohomology.Local.finite_quotient_range_powMonoidHom
    (K := F) (n := 2) (by norm_num)
  let S := insert (0 : F) (insert 1 (Set.range (fun q : Fˣ ⧸ H => (q.out : F))))
  have hs : S.Finite := ((Set.finite_range _).insert _).insert _
  refine ⟨S ∪ Neg.neg '' S,hs.union (hs.image _),Or.inl (Set.mem_insert _ _),
    Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert _ _)),?_,?_⟩
  · rintro x (hx|⟨y,hy,rfl⟩)
    · exact Or.inr ⟨x,hx,rfl⟩
    · exact Or.inl (by simpa using hy)
  · intro x hx
    let a := Units.mk0 x hx
    let q : Fˣ ⧸ H := a
    have ht : q.out / a ∈ H := QuotientGroup.eq_iff_div_mem.mp q.out_eq
    obtain ⟨t,ht⟩ := ht
    have he : t ^ 2 * a = q.out := eq_div_iff_mul_eq'.mp ht
    refine ⟨t,t.ne_zero,Or.inl (Set.mem_insert_of_mem _ (Set.mem_insert_of_mem _ ⟨q,?_⟩))⟩
    change (q.out : F) = _
    rw [← he, Units.val_mul, Units.val_pow_eq_pow_val, sq, mul_assoc]
    rfl

variable {F : Type} [Field F] {ι : Type} [Fintype ι] [DecidableEq ι]
local notation "M" => Matrix ι ι F

private theorem refl (Q : M) (hs : Qᵀ = Q ∨ Qᵀ = -Q) : Q.toBilin'.IsRefl := by
  intro x y h
  rw [Matrix.toBilin'_apply'] at h ⊢
  have hh : x ⬝ᵥ Qᵀ *ᵥ y = y ⬝ᵥ Q *ᵥ x := by
    rw [dotProduct_transpose_mulVec, dotProduct_comm]
  rw [← hh]
  rcases hs with hs|hs
  · rwa [hs]
  · rw [hs, neg_mulVec, dotProduct_neg, h, neg_zero]

private theorem skew (Q X : M) (h : Xᵀ * Q + Q * X = 0) (v w : ι → F) :
    Q.toBilin' (X.toLin' v) w = -Q.toBilin' v (X.toLin' w) := by
  have hs := congrArg (fun a : M => v ⬝ᵥ a *ᵥ w) h
  simp only [add_mulVec, dotProduct_add, zero_mulVec, dotProduct_zero, ← mulVec_mulVec] at hs
  rw [dotProduct_transpose_mulVec, dotProduct_comm (Q *ᵥ w)] at hs
  rw [Matrix.toBilin'_apply', Matrix.toBilin'_apply', Matrix.toLin'_apply, Matrix.toLin'_apply]
  exact eq_neg_of_add_eq_zero_left hs

private theorem gram (v : Basis ι F (ι → F)) (Q : M) (i j : ι) :
    let P := (Pi.basisFun F ι).toMatrix v
    (Pᵀ * Q * P) i j = Q.toBilin' (v i) (v j) := by
  have h := LinearMap.BilinForm.toMatrix_mul_basis_toMatrix (Pi.basisFun F ι) v Q.toBilin'
  rw [LinearMap.BilinForm.toMatrix_basisFun, LinearMap.BilinForm.toMatrix'_toBilin'] at h
  dsimp only
  rw [h, LinearMap.BilinForm.toMatrix_apply]

private theorem frame [CharZero F] (Q X : M) (hq : IsUnit Q) (hs : Qᵀ = Q ∨ Qᵀ = -Q)
    (hx : IsNilpotent X) (hsk : Xᵀ * Q + Q * X = 0) (A : Set F)
    (ha : 0 ∈ A) (ha' : 1 ∈ A) (han : ∀ x ∈ A, -x ∈ A)
    (har : ∀ x : F, x ≠ 0 → ∃ t : F, t ≠ 0 ∧ t * (t * x) ∈ A) :
    ∃ P : Mˣ, ∀ i j, (P.valᵀ * Q * P.val) i j ∈ A ∧ (P.valᵀ * (Q * X) * P.val) i j ∈ A := by
  let σ := (Matrix.transposeLinearEquiv ι ι F F).toLinearMap
  let tr := Matrix.traceLinearMap ι F F
  have htr (a : M) (h : ∀ c : M, tr (a * c) = 0) : a = 0 := by
    apply Matrix.ext_iff_trace_mul_right.mpr
    intro c
    rw [zero_mul, Matrix.trace_zero]
    exact h c
  obtain ⟨h,f,hh,hf,hn,hxf,hhx,hhf⟩ := Generic.skewTriple Q σ tr hq Matrix.transpose_mul
    Matrix.transpose_transpose hs Matrix.trace_mul_comm
    (fun _ u => (Matrix.isNilpotent_trace_of_isNilpotent u).eq_zero) htr X hx hsk
  let T : M ≃ₐ[F] End F (ι → F) := Matrix.toLinAlgEquiv'
  have h₁ : T X * T f - T f * T X = T h := by rw [← map_mul, ← map_mul, ← map_sub, hxf]
  have h₂ : T h * T X - T X * T h = (2 : F) • T X := by
    rw [← map_mul, ← map_mul, ← map_sub, hhx, map_smul]
  have h₃ : T h * T f - T f * T h = -((2 : F) • T f) := by
    rw [← map_mul, ← map_mul, ← map_sub, hhf, map_neg, map_smul]
  have hd : Q.toBilin'.Nondegenerate :=
    (Matrix.nondegenerate_iff_det_ne_zero.mpr ((Matrix.isUnit_iff_isUnit_det Q).mp hq).ne_zero).toBilin'
  obtain ⟨v,hv⟩ := stringFrame Q.toBilin' (T X) (T h) (T f) A (refl Q hs) hd
    (skew Q X hsk) (skew Q h hh) (skew Q f hf) (hx.map T) (hn.map T)
    h₁ h₂ h₃ ha ha' han har
  let e : ι ≃ Fin (finrank F (ι → F)) := Fintype.equivFinOfCardEq (finrank_pi F).symm
  let w := v.reindex e.symm
  let _ := Basis.invertibleToMatrix (Pi.basisFun F ι) w
  refine ⟨(isUnit_of_invertible ((Pi.basisFun F ι).toMatrix w)).unit,fun i j => ?_⟩
  have h' := hv (e i) (e j)
  have hw : Q.toBilin' (w i) (w j) ∈ A ∧ Q.toBilin' (w i) (T X (w j)) ∈ A := by
    simpa only [w, Basis.reindex_apply, Equiv.symm_symm] using h'
  exact ⟨(gram w Q i j).symm ▸ hw.1,by
    have hh' : (Q * X).toBilin' (w i) (w j) ∈ A := by
      rw [Matrix.toBilin'_apply', ← mulVec_mulVec, ← Matrix.toBilin'_apply']
      exact hw.2
    exact (gram w (Q * X) i j).symm ▸ hh'⟩

private theorem remove (P R : Mˣ) (B C : M) (h : P.valᵀ * B * P.val = R.valᵀ * C * R.val) :
    (P * R⁻¹).valᵀ * B * (P * R⁻¹).val = C := by
  rw [Units.val_mul, transpose_mul]
  calc
    _ = (R⁻¹).valᵀ * (P.valᵀ * B * P.val) * (R⁻¹).val := by simp only [mul_assoc]
    _ = C := by
      rw [h, ← mul_assoc, ← mul_assoc, ← transpose_mul, Units.mul_inv, transpose_one, one_mul,
        mul_assoc, Units.mul_inv, mul_one]

private theorem compare (P R : Mˣ) (Q X Y : M) (hq : IsUnit Q)
    (h₁ : P.valᵀ * Q * P.val = R.valᵀ * Q * R.val)
    (h₂ : P.valᵀ * (Q * X) * P.val = R.valᵀ * (Q * Y) * R.val)
    (h₃ : P.val.det = R.val.det) :
    ∃ g : Mˣ, g.valᵀ * Q * g.val = Q ∧ g.val.det = 1 ∧ X * g.val = g.val * Y := by
  let g := P * R⁻¹
  have hi : g.valᵀ * Q * g.val = Q := remove _ _ _ _ h₁
  refine ⟨g,hi,?_,?_⟩
  · rw [show g = P * R⁻¹ from rfl, Units.val_mul, det_mul, h₃, ← det_mul, Units.mul_inv, det_one]
  · have hgt : IsUnit g.valᵀ := (Matrix.isUnit_transpose _).mpr g.isUnit
    apply (hgt.mul hq).mul_right_inj.mp
    calc
      _ = g.valᵀ * (Q * X) * g.val := by simp only [mul_assoc]
      _ = Q * Y := remove P R _ _ h₂
      _ = _ := by rw [← mul_assoc _ g.val Y, hi]

variable {α β : Type}

private theorem det_range {D : Type} [Finite D] (c : α → D) (d : α → F)
    (h : ∀ x y, c x = c y → d x ^ 2 = d y ^ 2) : (Set.range d).Finite := by
  classical
  let g (i : Set.range c) := d i.property.choose
  apply ((Set.finite_range g).union ((Set.finite_range g).image Neg.neg)).subset
  rintro _ ⟨x,rfl⟩
  let i : Set.range c := ⟨c x,x,rfl⟩
  have hh : d x ^ 2 = g i ^ 2 := h x _ i.property.choose_spec.symm
  rcases sq_eq_sq_iff_eq_or_eq_neg.mp hh with hh|hh
  · exact Or.inl ⟨i,hh.symm⟩
  · exact Or.inr ⟨g i,Set.mem_range_self _,hh.symm⟩

theorem finite_of_code {D : Type} [Finite D] (c : α → D) (f : α → β)
    (h : ∀ x y, c x = c y → f x = f y) : (Set.range f).Finite := by
  classical
  apply (Set.finite_range (fun i : Set.range c => f i.property.choose)).subset
  rintro _ ⟨x,rfl⟩
  let i : Set.range c := ⟨c x,x,rfl⟩
  exact ⟨i,h _ _ i.property.choose_spec⟩

/-- Finiteness for any invariant of a nilpotent skew matrix unchanged
under conjugation by determinant-one isometries of the form. -/
theorem finite [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (Q : M) (hq : IsUnit Q) (hs : Qᵀ = Q ∨ Qᵀ = -Q)
    (X : α → M) (hx : ∀ x, IsNilpotent (X x)) (hsk : ∀ x, (X x)ᵀ * Q + Q * X x = 0)
    (f : α → β) (hinv : ∀ x y (g : Mˣ), g.valᵀ * Q * g.val = Q → g.val.det = 1 →
      X x * g.val = g.val * X y → f x = f y) :
    (Set.range f).Finite := by
  classical
  obtain ⟨A,ha,ha₀,ha₁,han,har⟩ := entries F
  have : Finite A := ha
  choose P hp using fun x => frame Q (X x) hq hs (hx x) (hsk x) A ha₀ ha₁ han har
  let c (x : α) (i j : ι) : A × A :=
    (⟨_,(hp x i j).1⟩,⟨_,(hp x i j).2⟩)
  let d (x : α) := (P x).val.det
  have key (x y : α) (h : c x = c y) :
      (P x).valᵀ * Q * (P x).val = (P y).valᵀ * Q * (P y).val ∧
      (P x).valᵀ * (Q * X x) * (P x).val = (P y).valᵀ * (Q * X y) * (P y).val := by
    constructor
    · ext i j
      exact congrArg (fun m : ι → ι → A × A => (m i j).1.val) h
    · ext i j
      exact congrArg (fun m : ι → ι → A × A => (m i j).2.val) h
  have hd : (Set.range d).Finite := by
    apply det_range c
    intro x y h
    have hh := congrArg Matrix.det (key x y h).1
    simp only [det_mul,det_transpose] at hh
    apply ((Matrix.isUnit_iff_isUnit_det _).mp hq).mul_right_inj.mp
    unfold d
    linear_combination hh
  have : Finite (Set.range d) := hd
  apply finite_of_code (fun x => (c x, (⟨d x,x,rfl⟩ : Set.range d)))
  intro x y h
  obtain ⟨h₁,h₂⟩ := key x y (congrArg Prod.fst h)
  have h₃ : d x = d y := congrArg (fun t => t.2.val) h
  obtain ⟨g,hi,hd',hg⟩ := compare (P x) (P y) Q (X x) (X y) hq h₁ h₂ h₃
  exact hinv x y g hi hd' hg

end Tempered.NilFrame

namespace SplitBC

private theorem gram_symmetry (F : Type) [Field F] (b : Family) (n : ℕ) :
    (gram b n F)ᵀ = gram b n F ∨ (gram b n F)ᵀ = -gram b n F := by
  cases b with
  | oddSO =>
    left
    ext i j
    rw [transpose_apply, gram_swap]
    simp [formSign]
  | sp =>
    right
    ext i j
    rw [transpose_apply, gram_swap]
    simp [formSign]

/-- Apply the determinant-one comparison to the adjoint action on
the split classical Lie algebra. -/
theorem splitNilFinite : SplitNilFiniteStatement := by
  intro F _ _ _ _ _ b n
  let _ := adjointAction b n F
  have hq : IsUnit (gram b n F) := by
    rw [← coe_gramUnit]
    exact (gramUnit b n F).isUnit
  apply Tempered.NilFrame.finite (gram b n F) hq (gram_symmetry F b n)
    (fun z : {z : lieSpace b n F // IsNilpotent z.val} => z.val.val)
    (fun z => z.property) (fun z => z.val.property)
  intro x y g hi hd hg
  have hm : g ∈ points b n F := by
    rw [points, Subgroup.mem_inf, UnitaryGroup.mem_ofForm_iff, AlgHom.coe_id, Matrix.map_id]
    refine ⟨hi,?_⟩
    split
    · exact MonoidHom.mem_ker.mpr (Units.ext hd)
    · exact Subgroup.mem_top _
  apply MulAction.orbit_eq_iff.mpr
  refine ⟨⟨g,hm⟩,Subtype.ext ?_⟩
  change g.val * y.val.val * (g⁻¹).val = x.val.val
  rw [← hg,mul_assoc,Units.mul_inv,mul_one]

end SplitBC
end Langlands.Endoscopy

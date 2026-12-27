import Langlands.Endoscopy.Real.ProductRealRotationBlockSection
import Langlands.Endoscopy.Real.ProductRealRotationSubgroups

/-! # Class sums on the actual restricted sections -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive
open TorusCocycle SignBlock

universe u v w r
variable {ι : Type} [LinearOrder ι] [Fintype ι] {s t : Shape}
  {k : s.I → ℕ} {l : t.I → ℕ} {C : Chamber t l} {a : Move t} {p : ι → Index t}
  {m : ℕ} {χ : RealWeil →* ℤˣ}

namespace SignBlock

/-- Keep the point or invert its distinguished circle coordinate. -/
def blockReflection (hn : s.NO = 2 * (m + 1)) (b : Bool) : Move s :=
  let id : Move s := (1,fun _ => false)
  if b then toggle (chamberOrder hn none) id else id

theorem flips_blockReflection (hn : s.NO = 2 * (m + 1)) (b : Bool) :
    flips (blockReflection hn b) = if b then -1 else 1 := by
  have hi : flips (s := s) (1,fun _ => false) = 1 := by simp [flips]
  cases b <;> simp only [blockReflection, Bool.false_eq_true, ite_false, ite_true, flips_toggle, hi]

omit [LinearOrder ι] in
theorem flips_restrictedMove (e : ι ≃ Index s) (p : ι → Index t) (a : Move t) :
    flips (restrictedMove e p a) = flipProduct (-1) (a.2 ∘ p) := by
  rw [flips,← Equiv.prod_comp e]
  simp only [restrictedMove,Function.comp_apply,Equiv.symm_apply_apply,flipProduct]

theorem flipProduct_blocks (z : Index t → ℤˣ) (a : Move t) :
    flipProduct (-1) (fun i : Pos z => a.2 i) * flipProduct (-1) (fun i : Neg z => a.2 i) =
      flips a :=
  Fintype.prod_subtype_mul_prod_subtype (fun i => z i = 1)
    (fun i => if a.2 i then (-1 : ℂ) else 1)

end SignBlock

variable [DecidableEq ι]

namespace Frame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
  (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (hn : s.NO = 2 * (m + 1))
  (hj : χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1)) (e : ι ≃o Index s)

/-- Signed class sum for the projected parameter, at the original or reflected Cartan point. -/
def restrictedTrace (C : Chamber t l) (a : Move t) (p : ι → Index t) (y : ι → Circle) (b : Bool) : ℂ :=
  F.signedClassSum.{u,v,w} hc μ
    (restrictedSection hn hj e.toEquiv p (C.exponent (unpermuted a)))
    (blockPoint hc ht hind e y (blockReflection hn b))

include hP in
theorem restrictedTrace_eq_ratio {D : RealData.{r} s} {x : RealSum}
    (hx : Discrete D x k) {B : Chamber s k} (hk : C.weight ∘ p = B.weight ∘ e)
    (a : Move t) (y : ι → Circle) (hy : delta (Circle.toUnits ∘ y) ≠ 0) (b : Bool) :
    restrictedTrace.{u,v,w} hc ht hind μ hn hj e C a p y b =
      ratio (C.weight ∘ p) (Circle.toUnits ∘ y)
        (if b then -flipProduct (-1) (a.2 ∘ p) else flipProduct (-1) (a.2 ∘ p)) := by
  symm
  refine ratio_eq_signedClassSum_of_move hc ht hP hind
    (restrictedSection_matches hn hj e.toEquiv p a hk hx) hx
    (restrictedSection_oriented hn hj e.toEquiv p a hk) μ e hk y hy (blockReflection hn b) ?_
  rw [flips_blockReflection,flips_restrictedMove]
  cases b <;> simp

end Frame

namespace SignBlock

/-- Link the model of a block of the common Weil parameter to its two class sums. -/
inductive IsRestrictedTrace (C : Chamber t l) (a : Move t) (p : ι → Index t) :
    {H : Type} → [Group H] → BlockModel ι H → ((ι → Circle) → Bool → ℂ) → Prop where
  | empty [IsEmpty ι] : IsRestrictedTrace C a p (emptyBlock ι) (fun _ b => if b then 0 else 1)
  | cartan {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
      [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
      [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
      {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
      (hP : R.IsCartanPositiveSystem 𝔥 P) [PreconnectedSpace (R.cartanSubgroup 𝔥)]
      {s : Shape} {F : Frame R 𝔥 P s} (hind : LinearIndependent ℝ F.form)
      {m : ℕ} {χ : RealWeil →* ℤˣ} (hn : s.NO = 2 * (m + 1))
      (hj : χ RealWeil.j = (-1 : ℤˣ) ^ (m + 1)) {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
      (hx : Discrete D x k) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure] (B : Chamber s k)
      (e : ι ≃o Index s) (hk : C.weight ∘ p = B.weight ∘ e) :
      IsRestrictedTrace C a p (orthogonalBlock ((chamberOrder hn).trans e.toEquiv.symm) hj)
        (Frame.restrictedTrace.{u,v,w} hc ht hind μ hn hj e C a p)

variable {H : Type} [Group H] {M : BlockModel ι H} {T : (ι → Circle) → Bool → ℂ}

theorem IsRestrictedTrace.eq_ratio (h : IsRestrictedTrace C a p M T)
    (y : ι → Circle) (hy : delta (Circle.toUnits ∘ y) ≠ 0) (b : Bool) :
    T y b = ratio (C.weight ∘ p) (Circle.toUnits ∘ y)
      (if b then -flipProduct (-1) (a.2 ∘ p) else flipProduct (-1) (a.2 ∘ p)) := by
  cases h with
  | empty => cases b <;> simp [ratio,alternant,Matrix.det_isEmpty,delta,flipProduct]
  | cartan hc ht hP hind hn hj hx μ B e hk =>
    exact Frame.restrictedTrace_eq_ratio hc ht hP hind μ hn hj e hx hk a y hy b

theorem IsRestrictedTrace.eq_classTrace (h : IsRestrictedTrace C a p M T)
    {L : (ι → Circle) → ℂ → ℂ} (hL : IsClassTrace (C.weight ∘ p) L)
    (y : ι → Circle) (hy : delta (Circle.toUnits ∘ y) ≠ 0) (b : Bool) :
    T y b = L y (if b then -flipProduct (-1) (a.2 ∘ p) else flipProduct (-1) (a.2 ∘ p)) := by
  rw [h.eq_ratio y hy b]
  apply hL.ratio_eq y hy
  rcases flipProduct_sign (a.2 ∘ p) with he | he <;> cases b <;> simp [he]

/-- Whenever the ordered weights support a smaller class trace, the same smaller
data can be used with the actual restricted parameter. -/
theorem exists_restrictedTrace_iff (C : Chamber t l) (a : Move t) (p : ι → Index t) :
    (∃ (H : Type) (_ : Group H) (M : BlockModel ι H) (T : (ι → Circle) → Bool → ℂ),
      IsRestrictedTrace.{u,v,w,r} C a p M T) ↔
    ∃ L, IsClassTrace.{u,v,w,r} (C.weight ∘ p) L := by
  constructor
  · rintro ⟨H,hH,M,T,h⟩
    cases h with
    | empty => exact ⟨_,.empty⟩
    | cartan hc ht hP hind hn hj hx μ B e hk =>
      exact ⟨_,.cartan hc ht hP hind (restrictedSection_matches hn hj e.toEquiv p a hk hx)
        hx μ B e hk⟩
  · rintro ⟨L,h⟩
    cases h with
    | empty => exact ⟨_,_,_,_,.empty⟩
    | cartan hc ht hP hind h hx μ B e hk =>
      exact ⟨_,_,_,_,.cartan hc ht hP hind (h.degree hx) (h.sign_j hx) hx μ B e hk⟩

variable {z : Index t → ℤˣ} {H₁ H₂ : Type} [Group H₁] [Group H₂]
  {M₁ : BlockModel (Pos z) H₁} {M₂ : BlockModel (Neg z) H₂}
  {L : (Pos z → Circle) → Bool → ℂ} {J : (Neg z → Circle) → Bool → ℂ}

/-- Evaluate the two projected sections at the original points and after
simultaneously reflecting the two blocks. -/
def jointTrace (z : Index t → ℤˣ) (L : (Pos z → Circle) → Bool → ℂ)
    (J : (Neg z → Circle) → Bool → ℂ) (y : Torus t) : ℂ :=
  let f := L (fun i => y i)
  let g := J (fun i => y i)
  f false * g false + f true * g true

theorem jointTrace_eq_ratioSum (hL : IsRestrictedTrace C a Subtype.val M₁ L)
    (hJ : IsRestrictedTrace C a Subtype.val M₂ J) (y : Torus t)
    (h₁ : delta (fun i : Pos z => Circle.toUnits (y i)) ≠ 0)
    (h₂ : delta (fun i : Neg z => Circle.toUnits (y i)) ≠ 0) :
    jointTrace z L J y = ratioSum z C.weight (coords y) (flips a) := by
  unfold jointTrace ratioSum
  dsimp only
  rw [hL.eq_ratio _ h₁, hJ.eq_ratio _ h₂, hL.eq_ratio _ h₁, hJ.eq_ratio _ h₂,
    ← flipProduct_blocks z a]
  rcases flipProduct_sign (a.2 ∘ (Subtype.val : Pos z → Index t)) with he | he
  · simp only [Function.comp_def] at he ⊢
    simp only [he, one_mul, Bool.false_eq_true, ite_false, ite_true]
    rfl
  · simp only [Function.comp_def] at he ⊢
    simp only [he, neg_one_mul, neg_neg, Bool.false_eq_true, ite_false, ite_true]
    exact add_comm _ _

end SignBlock
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan

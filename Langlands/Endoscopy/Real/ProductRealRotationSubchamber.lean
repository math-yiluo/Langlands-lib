import Langlands.Endoscopy.Real.ProductRealRotationBlockValues

/-! # Type D character sums in ordered subblocks -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

namespace SignBlock

variable {ι κ : Type*} [Fintype ι] [Fintype κ] [LinearOrder ι] [LinearOrder κ]

theorem ratio_reindex (e : ι ≃o κ) (k : κ → ℕ) (t : κ → ℂˣ) (d : ℂ) :
    ratio (k ∘ e) (t ∘ e) d = ratio k t d := by
  have h (c : ℂ) : (powers (k ∘ e) (t ∘ e) c).det = (powers k t c).det :=
    Matrix.det_submatrix_equiv_self e.toEquiv (powers k t c)
  have hδ : delta (t ∘ e) = delta t := by
    apply Fintype.prod_equiv e.toEquiv
    intro i
    apply Fintype.prod_equiv e.toEquiv
    intro j
    simp only [Function.comp_apply,OrderIso.coe_toEquiv,OrderIso.lt_iff_lt]
  rw [ratio,ratio,hδ,alternant,alternant,h,h]

end SignBlock

universe u v w r
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {C : Chamber s k} {a : Move s}

theorem Chamber.parityAlternant_eq_signBlock (C : Chamber s k) (a : Move s)
    (t : Coordinates s) :
    C.parityAlternant a t = SignBlock.alternant C.weight t (flips a) := by
  rw [SignBlock.alternant_sum _ _ _ (flips_sign a)]
  exact (Finset.sum_subtype (F := inferInstanceAs (Fintype (ParityMoves a)))
    (p := fun b : Move s => flips a = flips b) (Finset.univ.filter (fun b => flips a = flips b))
    (by simp) (SignBlock.signedTerm C.weight t)).symm

namespace Frame

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a))
  [PreconnectedSpace (R.cartanSubgroup 𝔥)]

local notation "H" => R.cartanSubgroup 𝔥
local notation "q" => identityComponentCartanNumeratorSign P P hc

/-- Class sum with its compact Cartan numerator sign removed. -/
def signedClassSum (F : Frame R 𝔥 P s) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (φ : OrthogonalSection m χ) (t : H) : ℂ :=
  q * ∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val

include ht hP hind h hx ha in
/-- A parity quotient whose ordered weights and coordinates are those of a regular
point of a smaller even orthogonal frame is its signed class sum. -/
theorem ratio_eq_classSum {ι : Type*} [Fintype ι] [LinearOrder ι]
    (he : s.NO % 2 = 0) (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (y : H) (hr : R.IsRegular (y.val : G))
    {n : ι → ℕ} {t : ι → ℂˣ} {d : ℂ} (e : ι ≃o Index s)
    (hk : n = C.weight ∘ e) (hty : t = F.values y ∘ e) (hd : d = flips a) :
    SignBlock.ratio n t d = F.signedClassSum.{u,v,w} hc μ φ y := by
  have hq : q * q = 1 := by
    unfold identityComponentCartanNumeratorSign
    rw [Finset.sdiff_self,Finset.card_empty,pow_zero,mul_one,← mul_pow,neg_mul_neg,
      one_mul,one_pow]
  rw [hk,hty,hd,SignBlock.ratio_reindex,SignBlock.ratio,delta_eq_denominator he,
    ← C.parityAlternant_eq_signBlock,signedClassSum,
    classSum_eq_alternant hc ht hP hind h hx ha μ y hr,← mul_div_assoc,← mul_assoc,hq,one_mul]

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan

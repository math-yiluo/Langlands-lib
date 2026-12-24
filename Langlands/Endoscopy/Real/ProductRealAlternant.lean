import Langlands.Endoscopy.Real.ProductRealAbsolute
import Langlands.Endoscopy.Real.ProductRealChamberOrientation
import Langlands.Endoscopy.Real.ProductRealFrameDenominator

/-! # The type D alternant for the oriented class sum -/

noncomputable section
set_option autoImplicit false
open scoped Classical

namespace Langlands.Endoscopy.Real.ProductGlobalization.Cartan

open RealReductive RealReductive.RealReductiveGroup CM Parameter Weil.Archimedean MeasureTheory
open scoped RealReductive

universe u v w r
variable {s : Shape} {k : s.I → ℕ} {D : RealData.{r} s} {x : RealSum}
  {m : ℕ} {χ : RealWeil →* ℤˣ} {φ : OrthogonalSection m χ} {C : Chamber s k} {a : Move s}

/-- The type D alternant on the coset with the specified flip parity. -/
def Chamber.parityAlternant (C : Chamber s k) (a : Move s) (t : Coordinates s) : ℂ :=
  ∑ b : ParityMoves a, ((b.val.1.sign : ℤ) : ℂ) * ∏ j, (act b.val t j : ℂ) ^ C.weight j

theorem Chamber.exponent_values (C : Chamber s k) (b : Move s) (t : Coordinates s) :
    (∏ i, ((t i ^ C.exponent b i : ℂˣ) : ℂ)) = ∏ j, (act b t j : ℂ) ^ C.weight j := by
  rw [← Equiv.prod_comp b.1]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [exponent, Equiv.symm_apply_apply, act]
  split <;> simp [Units.val_inv_eq_inv_val,Units.val_pow_eq_pow_val]

namespace Frame
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {𝔥 : LieSubalgebra ℝ R.lieAlgebra}
  {P : Finset (𝔥 →ₗ[ℝ] ℂ)} (hc : R.IsConnectedRealPoints) (ht : R.IsCompactCartan 𝔥)
  (hP : R.IsCartanPositiveSystem 𝔥 P) {F : Frame R 𝔥 P s}
  (hind : LinearIndependent ℝ F.form) (h : MatchesOrthogonal x φ) (hx : Discrete D x k)
  (ha : OrientedSpectrum φ (C.exponent a))

local notation "B" => R.rhoCover 𝔥 P
local notation "H" => R.cartanSubgroup 𝔥
local notation "hh" => IsCompactCartan.isThetaStableCartan R ht
local notation "q" => identityComponentCartanNumeratorSign P P hc

include ht hP hind h hx ha

theorem orientedSum_eq_alternant (y : B) :
    F.orientedSum (φ := φ) (F.orientedSign hc) y =
      (F.coverFactor y : ℂ) * (q * C.parityAlternant a (F.values y.val.1)) := by
  let _ := finite_orientedSpectrum h hx
  let _ := Fintype.ofFinite {e : Index s → ℤ // OrientedSpectrum φ e}
  rw [orientedSum,finsum_eq_sum_of_fintype,← Equiv.sum_comp (ha.moveEquiv h hx),
    Chamber.parityAlternant,Finset.mul_sum,Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  change parameterSign hc P (F.weightForm (C.exponent b.val)) *
    (F.weightLift (C.exponent b.val) y : ℂ) = _
  have hn : s.NO % 2 = 0 := by have := h.degree hx; omega
  rw [parameterSign_exponent hc ht hP hind, orientation, hn, pow_zero, one_mul,
    weightLift_values, C.exponent_values]
  ring

variable [PreconnectedSpace (R.cartanSubgroup 𝔥)]

/-- The sum of the regular characters, once per oriented equivalence class,
on a regular Cartan point. The expression is independent of the cover lift. -/
theorem classSum_eq_alternant (μ : Measure R.zeroGroup) [μ.IsHaarMeasure]
    (t : H) (hr : R.IsRegular (t.val : G)) :
    (∑ᶠ c : F.OrientedClasses.{u,v,w} μ φ, classCharacter c t.val) =
      q * C.parityAlternant a (F.values t) / denominator (F.values t) := by
  apply (eq_div_iff (F.denominator_values_ne hc ht hP t hr)).mpr
  rw [mul_comm]
  obtain ⟨y,rfl⟩ := R.rhoCoverProjection_surjective 𝔥 P t
  have hy : y ∈ R.rhoCoverRegularSet 𝔥 P := fun α hα =>
    cartanRootCharacter_ne_one_of_regular hc hh (hP.isCartanRoot hα) _ hr
  have he := classSum_eq_signed.{u,v,w,r} hc ht hP hind h hx μ y hy
  rw [F.weylDenominator_values hc ht hP,orientedSum_eq_alternant hc ht hP hind h hx ha,
    mul_assoc] at he
  exact mul_left_cancel₀ (F.coverFactor y).ne_zero he

end Frame
end Langlands.Endoscopy.Real.ProductGlobalization.Cartan

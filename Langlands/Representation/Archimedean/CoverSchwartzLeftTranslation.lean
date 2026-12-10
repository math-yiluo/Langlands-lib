import Langlands.Representation.Archimedean.CoverSchwartzSeries
import Mathlib.MeasureTheory.Group.Measure

/-! # Left translation in the cover Schwartz space -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Function Langlands.RealReductive MeasureTheory Filter

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)
  {E : Type*} [Group E] (p : E →* G)

local notation "A" => coverAlgebraicScale R p
local notation "Dir" => R.lieAlgebra ⊕ R.lieAlgebra

/-- The scale of any element is at least one. -/
theorem one_le_coverAlgebraicScale (a : E) : 1 ≤ A a :=
  le_max_left _ _

/-- The lifted algebraic scale is invariant under inversion. -/
theorem coverAlgebraicScale_inv (a : E) : A a⁻¹ = A a := by
  simp only [coverAlgebraicScale, map_inv, inv_inv, max_comm ‖((R.toUnits (p a))⁻¹ :
    𝔸ˣ).val‖]

/-- The lifted algebraic scale is submultiplicative. -/
theorem coverAlgebraicScale_mul_le (a b : E) : A (a * b) ≤ A a * A b := by
  let u := R.toUnits (p a)
  let v := R.toUnits (p b)
  have hu : ‖(u : 𝔸)‖ ≤ A a := (le_max_left _ _).trans (le_max_right _ _)
  have hu' : ‖(↑u⁻¹ : 𝔸)‖ ≤ A a := (le_max_right _ _).trans (le_max_right _ _)
  have hv : ‖(v : 𝔸)‖ ≤ A b := (le_max_left _ _).trans (le_max_right _ _)
  have hv' : ‖(↑v⁻¹ : 𝔸)‖ ≤ A b := (le_max_right _ _).trans (le_max_right _ _)
  have hnon (x : E) : 0 ≤ A x := zero_le_one.trans (one_le_coverAlgebraicScale R p x)
  have hab : A (a * b) = max 1 (max ‖(u : 𝔸) * (v : 𝔸)‖
      ‖(↑v⁻¹ : 𝔸) * (↑u⁻¹ : 𝔸)‖) := by
    simp only [coverAlgebraicScale, map_mul, mul_inv_rev, Units.val_mul, u, v]
  rw [hab]
  refine max_le (one_le_mul_of_one_le_of_one_le
    (one_le_coverAlgebraicScale R p a) (one_le_coverAlgebraicScale R p b)) (max_le ?_ ?_)
  · exact (norm_mul_le _ _).trans (mul_le_mul hu hv (norm_nonneg _) (hnon a))
  · rw [mul_comm (A a)]
    exact (norm_mul_le _ _).trans (mul_le_mul hv' hu' (norm_nonneg _) (hnon b))

/-- The scale on the nonnegative powers of a fixed element grows at most geometrically. -/
theorem coverAlgebraicScale_pow_le (a : E) (n : ℕ) : A (a ^ n) ≤ A 1 * A a ^ n := by
  induction n with
  | zero => simp
  | succ n ih =>
      rw [pow_succ a, pow_succ (A a), ← mul_assoc]
      exact (coverAlgebraicScale_mul_le R p _ _).trans
        (mul_le_mul_of_nonneg_right ih (zero_le_one.trans (one_le_coverAlgebraicScale R p a)))

/-- Left translation by `a` sends left directions to their transforms by
the adjoint of `a⁻¹` and preserves right directions. -/
def coverLeftTranslateDirection (a : E) : Dir → Dir :=
  Sum.map (R.adjoint (p a⁻¹)) id

private def leftTranslateOrbitPoint (a : E) (z : E × E) : E × E := (z.1 * a, z.2)

variable [TopologicalSpace E] [IsTopologicalGroup E] (hp : IsFiniteCentralCover p)

local notation "Γ" => coverLeftRightOneParameter R p

include hp in
private theorem leftTranslateOrbitPoint_mul_oneParameter (a : E) (z : E × E)
    (i : Dir) (t : ℝ) :
    leftTranslateOrbitPoint a (z * Γ i (Multiplicative.ofAdd t)) =
      leftTranslateOrbitPoint a z *
        Γ (coverLeftTranslateDirection R p a i) (Multiplicative.ofAdd t) := by
  cases i with
  | inl X =>
      have h : R.coverExp p (t • R.adjoint (p a⁻¹) X) =
          a⁻¹ * R.coverExp p (t • X) * a := by
        rw [← map_smul]
        simpa only [inv_inv] using R.coverExp_adjoint p hp a⁻¹ (t • X)
      simp only [leftTranslateOrbitPoint, coverLeftTranslateDirection, Sum.map_inl,
        coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inl_apply,
        Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, mul_one, R.coverOneParameter_apply p hp, h]
      congr 1
      group
  | inr X =>
      simp only [leftTranslateOrbitPoint, coverLeftTranslateDirection, Sum.map_inr, id_eq,
        coverLeftRightOneParameter, MonoidHom.comp_apply, MonoidHom.inr_apply,
        Prod.mk_mul_mk, Prod.fst_mul, Prod.snd_mul, mul_one]

variable [MeasurableSpace E] (μ : Measure E)

local notation "S" => CoverSchwartzSpace R p μ
local notation "O" => coverSchwartzOrbitDerivative R p μ
local notation "W" => coverWeightedDerivative R p
local notation "L" => coverSchwartzDerivative R p μ

omit [IsTopologicalGroup E] in
private theorem orbitDerivative_diagonal (f : S) (a : E) (w : List Dir) (z : E × E) :
    O f w ((a, a) * z) = O f w z := by
  induction w generalizing z with
  | nil => simp [coverSchwartzOrbitDerivative, iteratedRightDerivative, coverLeftRightOrbit,
      mul_assoc]
  | cons i w ih =>
      have hd := (coverSchwartzOrbitDerivative_spec R p μ f).2.1 i w
      apply (hd ((a, a) * z)).unique
      exact (hd z).congr_of_eventuallyEq (Eventually.of_forall fun t => by
        change O f w (((a, a) * z) * Γ i (Multiplicative.ofAdd t)) =
          O f w (z * Γ i (Multiplicative.ofAdd t))
        rw [mul_assoc, ih])

private def translatedDerivative (a : E) (f : S) (w : List Dir) (z : E × E) : ℂ :=
  O f (w.map (coverLeftTranslateDirection R p a)) (leftTranslateOrbitPoint a z)

local notation "D" => translatedDerivative R p μ

omit [IsTopologicalGroup E] in
private theorem translatedDerivative_nil (a : E) (f : S) :
    D a f [] = coverLeftRightOrbit (fun g => f.val (a⁻¹ * g)) := by
  funext z
  simp [translatedDerivative, leftTranslateOrbitPoint, coverSchwartzOrbitDerivative,
    iteratedRightDerivative, coverLeftRightOrbit, mul_assoc]

private theorem continuous_translatedDerivative (a : E) (f : S) (w : List Dir) :
    Continuous (D a f w) :=
  ((coverSchwartzOrbitDerivative_spec R p μ f).1 _).comp
    ((continuous_fst.mul continuous_const).prodMk continuous_snd)

include hp in
private theorem hasDerivAt_translatedDerivative (a : E) (f : S)
    (i : Dir) (w : List Dir) (z : E × E) :
    HasDerivAt (fun t : ℝ => D a f w (z * Γ i (Multiplicative.ofAdd t)))
      (D a f (i :: w) z) 0 :=
  ((coverSchwartzOrbitDerivative_spec R p μ f).2.1
    (coverLeftTranslateDirection R p a i) (w.map (coverLeftTranslateDirection R p a))
    (leftTranslateOrbitPoint a z)).congr_of_eventuallyEq
    (Eventually.of_forall fun t => by
      let v := w.map (coverLeftTranslateDirection R p a)
      change O f v (leftTranslateOrbitPoint a (z * Γ i (Multiplicative.ofAdd t))) =
        O f v (leftTranslateOrbitPoint a z *
          Γ (coverLeftTranslateDirection R p a i) (Multiplicative.ofAdd t))
      rw [leftTranslateOrbitPoint_mul_oneParameter R p hp])

omit [IsTopologicalGroup E] in
private theorem norm_weightedTranslatedDerivative_le (a : E) (f : S) (w : List Dir)
    (m : ℕ) (g : E) :
    ‖W m (D a f w) g‖ ≤
      A a ^ m * ‖W m (O f (w.map (coverLeftTranslateDirection R p a))) (a⁻¹ * g)‖ := by
  have h : O f (w.map (coverLeftTranslateDirection R p a)) (a, g) =
      O f (w.map (coverLeftTranslateDirection R p a)) (1, a⁻¹ * g) := by
    simpa only [Prod.mk_mul_mk, mul_one, mul_inv_cancel_left] using
      orbitDerivative_diagonal R p μ f a (w.map (coverLeftTranslateDirection R p a))
        (1, a⁻¹ * g)
  have hscale : A g ≤ A a * A (a⁻¹ * g) := by
    simpa only [mul_inv_cancel_left] using coverAlgebraicScale_mul_le R p a (a⁻¹ * g)
  have hnorm (x : E) : ‖(A x : ℂ)‖ = A x :=
    Complex.norm_real _ |>.trans (Real.norm_of_nonneg (zero_le_one.trans
      (one_le_coverAlgebraicScale R p x)))
  change ‖(A g : ℂ) ^ m * O f (w.map (coverLeftTranslateDirection R p a)) (1 * a, g)‖ ≤
    A a ^ m *
      ‖(A (a⁻¹ * g) : ℂ) ^ m * O f (w.map (coverLeftTranslateDirection R p a)) (1, a⁻¹ * g)‖
  rw [one_mul, h, norm_mul, norm_mul, norm_pow, norm_pow, hnorm, hnorm, ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_left₀ (zero_le_one.trans (one_le_coverAlgebraicScale R p g)) hscale _)
    (norm_nonneg _)

variable [BorelSpace E] [MeasurableMul E] [μ.IsMulLeftInvariant]

include hp in
private theorem memLp_weightedTranslatedDerivative (a : E) (f : S) (w : List Dir) (m : ℕ) :
    MemLp (W m (D a f w)) 1 μ := by
  have hh := (coverSchwartzOrbitDerivative_spec R p μ f).2.2
    (w.map (coverLeftTranslateDirection R p a)) m
  have hcomp := (hh.comp_measurePreserving (measurePreserving_mul_left μ a⁻¹)).const_smul
    (A a ^ m)
  have hc : Continuous (W m (D a f w)) := by
    change Continuous (fun g : E => (A g : ℂ) ^ m * D a f w (1, g))
    exact ((Complex.continuous_ofReal.comp (R.continuous_coverAlgebraicScale p hp)).pow m).mul
      ((continuous_translatedDerivative R p μ a f w).comp (continuous_const.prodMk continuous_id))
  refine hcomp.of_le hc.aestronglyMeasurable (Eventually.of_forall fun g => ?_)
  simpa only [Pi.smul_apply, comp_apply, norm_smul, Real.norm_of_nonneg
    (pow_nonneg (zero_le_one.trans (one_le_coverAlgebraicScale R p a)) _)] using
    norm_weightedTranslatedDerivative_le R p μ a f w m g

include hp in
/-- Left translation by a fixed element preserves the cover Schwartz space. -/
def coverSchwartzLeftTranslate (a : E) (f : S) : S :=
  ⟨fun g => f.val (a⁻¹ * g), D a f, translatedDerivative_nil R p μ a f,
    continuous_translatedDerivative R p μ a f, hasDerivAt_translatedDerivative R p hp μ a f,
    memLp_weightedTranslatedDerivative R p hp μ a f⟩

include hp in
/-- The orbit words of a translate are the transformed words of the original function
evaluated at `(x * a, y)`. -/
theorem coverSchwartzOrbitDerivative_leftTranslate (a : E) (f : S) (w : List Dir) (z : E × E) :
    O (coverSchwartzLeftTranslate R p hp μ a f) w z =
      O f (w.map (coverLeftTranslateDirection R p a)) (z.1 * a, z.2) :=
  congrFun (coverSchwartzOrbitDerivative_eq R p μ _ (D a f) (translatedDerivative_nil R p μ a f)
    (hasDerivAt_translatedDerivative R p hp μ a f) w) z

include hp in
/-- Each translated weighted `L¹` coordinate is controlled by the original coordinate
for the transformed word, times the scale of the translating element to the weight exponent. -/
theorem norm_coverSchwartzDerivative_leftTranslate_le (a : E) (f : S) (w : List Dir) (m : ℕ) :
    ‖L w m (coverSchwartzLeftTranslate R p hp μ a f)‖ ≤
      A a ^ m * ‖L (w.map (coverLeftTranslateDirection R p a)) m f‖ := by
  let v := w.map (coverLeftTranslateDirection R p a)
  let c : ℝ := A a ^ m
  have hc : 0 ≤ c := pow_nonneg (zero_le_one.trans (one_le_coverAlgebraicScale R p a)) _
  have hh := (coverSchwartzOrbitDerivative_spec R p μ f).2.2 v m
  have hpres := measurePreserving_mul_left μ a⁻¹
  have hh' := hh.comp_measurePreserving hpres
  have htr := memLp_weightedTranslatedDerivative R p hp μ a f w m
  rw [coverSchwartzDerivative_eq_toLp R p μ _ (D a f) (translatedDerivative_nil R p μ a f)
    (hasDerivAt_translatedDerivative R p hp μ a f) w m htr]
  calc
    ‖htr.toLp _‖ ≤ ‖c • hh'.toLp _‖ := by
      apply Lp.norm_le_norm_of_ae_le
      filter_upwards [MemLp.coeFn_toLp htr, Lp.coeFn_smul c (hh'.toLp _),
        MemLp.coeFn_toLp hh'] with g hg hg' hgg
      simp only [hg, hg', Pi.smul_apply, hgg, comp_apply, norm_smul, Real.norm_of_nonneg hc]
      exact norm_weightedTranslatedDerivative_le R p μ a f w m g
    _ = c * ‖L v m f‖ := by
      change ‖c • hh'.toLp _‖ = c * ‖hh.toLp _‖
      rw [norm_smul, Real.norm_of_nonneg hc, ← Lp.toLp_compMeasurePreserving hh hpres,
        Lp.norm_compMeasurePreserving]

end Langlands.Archimedean

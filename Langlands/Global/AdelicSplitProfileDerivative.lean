import Langlands.Analysis.PolynomialExponentialSpace
import Langlands.Analysis.PolynomialExponentialLimitLoose
import Langlands.Global.AdelicStandardPositiveLog
import Langlands.Global.AdelicNormOneAmbientWordAdjoint
import Mathlib.Analysis.Calculus.Deriv.Slope

/-! # Split polynomial-exponential profiles under differentiation -/

noncomputable section

open CategoryTheory AlgebraicGeometry Filter
open scoped CategoryTheory.MonObj Classical Topology

set_option autoImplicit false

namespace Langlands.Analysis.PolyExpLimit

open Polynomial
open Langlands.Global (polynomialFunctions)

/-- Distinct real-linear frequencies determine the individual polynomial
coefficients of a finite exponential sum. -/
theorem polyExpCombination_injective_on_finset {V : Type} [AddCommGroup V] [Module ℝ V]
    (S : Finset (V →ₗ[ℝ] ℂ)) (n : ℕ) :
    Function.Injective (polyExpCombination (fun a : S => a.val) n) := by
  rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
  intro p hp
  obtain ⟨w, hw⟩ := exists_separating S
  funext a
  apply Subtype.ext
  funext x
  choose q _ hq using fun b : S => exists_line_poly (p b).property x w
  let r (b : S) := C (Complex.exp (b.val x)) * q b
  have hline (t : ℝ) :
      ev Finset.univ (fun b : S => b.val w) r t =
        polyExpCombination (fun b : S => b.val) n p (x + t • w) := by
    rw [ev, polyExpCombination_apply]
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [hq b t, map_add, map_smul, Complex.real_smul, Complex.exp_add]
    simp only [r, eval_mul, eval_C, mul_comm (t : ℂ) (b.val w)]
    ring
  have hz : r a = 0 := ev_eq_zero_of_forall Finset.univ (fun b : S => b.val w)
    (fun b _ c _ h => Subtype.ext (hw b.val b.property c.val c.property h)) r
    (fun t => by rw [hline, hp, Pi.zero_apply]) a (Finset.mem_univ _)
  have h := congrArg (Polynomial.eval (0 : ℂ)) hz
  have hq₀ : (q a).eval 0 = (p a : V → ℂ) x := by simpa using (hq a 0).symm
  have : Complex.exp (a.val x) * (p a : V → ℂ) x = 0 := by
    simpa only [r, eval_mul, eval_C, hq₀, eval_zero] using h
  exact (mul_eq_zero.mp this).resolve_left (Complex.exp_ne_zero _)

end Langlands.Analysis.PolyExpLimit

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme AdelicGroupPoints InfiniteAdelicGroupPoints
  Automorphic.GroupSchemeFunctions Langlands.Analysis
open Langlands.Analysis.PolyExpLimit (polyExpCombination_injective_on_finset pol_translate)

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (J : StandardIndex F G fam.i fam.ν)

local notation "Points" => AdelicGroupPoints F G
local notation "P" => fam.P J
local notation "V" => RealCharacterDual F P
local notation "A" => fam.positiveSplitComponent J
local notation "incl" => map F P G (fam.p J)
local notation "logA" => fun a : A => characterLog F P a.val
local notation "Param" => ComplexCharacterParameter F P

/-- The split orbit at each base point admits a bounded-degree expansion
with frequencies in the same finite set. -/
def HasSplitOrbitProfile (S : Finset (V →ₗ[ℝ] ℂ)) (n : ℕ) (f : Points → ℂ) : Prop :=
  ∀ g : Points, ∃ p : S → polynomialFunctions V n, ∀ a : A,
    f (incl a.val * g) = polyExpCombination (fun b : S => b.val) n p (logA a)

set_option maxHeartbeats 2600000 in
/-- Pointwise differentiation preserves the finite set of split frequencies
and the degree bound of the profiles. -/
theorem HasSplitOrbitProfile.hasDerivAt {S : Finset (V →ₗ[ℝ] ℂ)} {n : ℕ}
    {f : ℝ → Points → ℂ} {f' : Points → ℂ}
    (hf : ∀ t, fam.HasSplitOrbitProfile J S n (f t))
    (hd : ∀ g, HasDerivAt (fun t => f t g) (f' g) 0) :
    fam.HasSplitOrbitProfile J S n f' := by
  intro g
  obtain ⟨hV, e, helog⟩ := fam.standardPositiveLog J
  let : FiniteDimensional ℝ V := hV
  let w (a : V) := e.symm (Multiplicative.ofAdd a)
  have hw (a : V) : logA (w a) = a := by
    change characterLog F P (w a).val = a
    rw [← helog (w a)]
    simp [w]
  have hw' (a : A) : w (logA a) = a := by
    change w (characterLog F P a.val) = a
    rw [← helog a]
    simp [w]
  let W := polyExpSpace (fun b : S => b.val) n
  let : FiniteDimensional ℂ W := finiteDimensional_polyExpSpace _ _
  let H (t : ℝ) (x : V) := f t (incl (w x).val * g)
  let H' (x : V) := f' (incl (w x).val * g)
  have hH (t : ℝ) : H t ∈ W := by
    obtain ⟨p, hp⟩ := hf t g
    refine ⟨p, funext fun x => ?_⟩
    have he := hp (w x)
    rw [hw] at he
    exact he.symm
  have htendsto : Tendsto (fun t : ℝ => t⁻¹ • (H t - H 0)) (𝓝[≠] (0 : ℝ)) (𝓝 H') :=
    tendsto_pi_nhds.mpr fun x => by
      simpa only [zero_add, H, H', Pi.smul_apply, Pi.sub_apply] using
        (hd (incl (w x).val * g)).tendsto_slope_zero
  have hmem : H' ∈ W := W.closed_of_finiteDimensional.mem_of_tendsto htendsto
    (Eventually.of_forall fun t => by
      have h := W.smul_mem (((t⁻¹ : ℝ) : ℂ)) (W.sub_mem (hH t) (hH 0))
      convert h using 1)
  obtain ⟨p, hp⟩ := hmem
  refine ⟨p, fun a => ?_⟩
  rw [hp]
  change f' (incl a.val * g) = f' (incl (w (logA a)).val * g)
  rw [hw']

set_option maxHeartbeats 3200000 in
/-- A split profile gives actual global summands with polynomial orbits
of each corresponding exponent. The summands are the coefficients at
the identity of the split component. -/
theorem HasSplitOrbitProfile.exists_polynomialOrbit_decomposition
    {S : Finset (V →ₗ[ℝ] ℂ)} {n : ℕ} {f : Points → ℂ}
    (hprof : fam.HasSplitOrbitProfile J S n f)
    (lam : S → Param) (hlam : ∀ b, complexParameterPairing F P (lam b) = b.val) :
    ∃ f₀ : S → Points → ℂ,
      (∀ b, fam.HasPolynomialOrbit J (lam b) n (f₀ b)) ∧ f = ∑ b, f₀ b := by
  choose p hp using hprof
  obtain ⟨_, e, helog⟩ := fam.standardPositiveLog J
  let f₀ (b : S) (g : Points) := (p g b : V → ℂ) 0
  refine ⟨f₀, ?_, ?_⟩
  · intro j g
    refine ⟨(p g j : V → ℂ), (p g j).property, fun a ha => ?_⟩
    let b : A := ⟨a, ha⟩
    let q (j : S) : polynomialFunctions V n :=
      ⟨fun v => Complex.exp (j.val (logA b)) * (p g j : V → ℂ) (v + logA b),
        (polynomialFunctions V n).smul_mem _ (pol_translate (p g j).property (logA b))⟩
    have hq : p (incl a * g) = q := by
      apply polyExpCombination_injective_on_finset S n
      funext v
      let c := e.symm (Multiplicative.ofAdd v)
      have hc : logA c = v := by
        change characterLog F P c.val = v
        rw [← helog c]
        simp [c]
      have he := hp (incl a * g) c
      rw [hc] at he
      have hm : f (incl c.val * (incl a * g)) =
          polyExpCombination (fun j : S => j.val) n (p g) (logA (c * b)) := by
        rw [← mul_assoc, ← map_mul]
        exact hp g (c * b)
      rw [← he, hm, polyExpCombination_apply, polyExpCombination_apply]
      have hlog : logA (c * b) = v + logA b := by
        change characterLog F P (c.val * b.val) = v + logA b
        rw [characterLog_mul, show characterLog F P c.val = v from hc]
      rw [hlog]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [q, map_add, Complex.exp_add]
      ring
    change (p (incl a * g) j : V → ℂ) 0 * parameterPower F P (-(lam j)) a =
      (p g j : V → ℂ) (characterLog F P a)
    rw [hq]
    simp only [q, zero_add, parameterPower, map_neg, LinearMap.neg_apply, hlam, Complex.exp_neg]
    change Complex.exp (j.val (logA b)) * (p g j : V → ℂ) (logA b) *
      (Complex.exp (j.val (logA b)))⁻¹ = (p g j : V → ℂ) (logA b)
    field_simp
  · funext g
    have h := hp g 1
    simpa only [polyExpCombination_apply, Subgroup.coe_one, map_one, one_mul, characterLog_one,
      map_zero, Complex.exp_zero, mul_one, Finset.sum_apply, f₀] using h

set_option maxHeartbeats 2300000 in
/-- A polynomial-orbit decomposition gives a split profile. Summands
with the same frequency contribute to the same polynomial coefficient. -/
theorem hasSplitOrbitProfile_of_decomposition {I : Type*} [Fintype I] {n : ℕ}
    {lam : I → Param} {f : I → Points → ℂ}
    (h : ∀ j, fam.HasPolynomialOrbit J (lam j) n (f j)) :
    fam.HasSplitOrbitProfile J
      (Finset.univ.image (fun i : I => complexParameterPairing F P (lam i))) n (∑ j, f j) := by
  intro g
  let freq (j : I) := complexParameterPairing F P (lam j)
  let S := Finset.univ.image freq
  let b (j : I) : S := ⟨freq j, Finset.mem_image.mpr ⟨j, Finset.mem_univ _, rfl⟩⟩
  choose p hp hpol using fun j => h j g
  let q (j : I) : polynomialFunctions V n := ⟨p j, hp j⟩
  let addend (j : I) : S → polynomialFunctions V n := Pi.single (b j) (q j)
  refine ⟨∑ j, addend j, fun a => ?_⟩
  rw [map_sum, Finset.sum_apply, Finset.sum_apply]
  refine Finset.sum_congr rfl fun j _ => ?_
  have he : f j (incl a.val * g) * Complex.exp (-(freq j (logA a))) = (q j : V → ℂ) (logA a) := by
    simpa only [StandardParabolicFamily.unnormalizedAction, parameterPower, map_neg, LinearMap.neg_apply]
      using hpol j a.val a.property
  have he' : f j (incl a.val * g) = (q j : V → ℂ) (logA a) * Complex.exp (freq j (logA a)) := by
    rw [← he, mul_assoc, ← Complex.exp_add, neg_add_cancel, Complex.exp_zero, mul_one]
  rw [he', polyExpCombination_apply]
  rw [Finset.sum_eq_single (b j)]
  · simp [addend, b, freq]
  · intro j' _ hne
    simp [addend, Pi.single_eq_of_ne hne]
  · simp

set_option maxHeartbeats 2700000 in
/-- Recover a polynomial-orbit decomposition indexed by the original
labels. For each frequency use one representative label and give zero
summands to the other labels with that frequency. -/
theorem HasSplitOrbitProfile.exists_decomposition_with_labels {I : Type*} [Fintype I]
    {n : ℕ} (lam : I → Param) {f : Points → ℂ}
    (h : fam.HasSplitOrbitProfile J (Finset.univ.image (fun i => complexParameterPairing F P (lam i))) n f) :
    ∃ f₀ : I → Points → ℂ, (∀ i, fam.HasPolynomialOrbit J (lam i) n (f₀ i)) ∧ f = ∑ i, f₀ i := by
  let frequency (i : I) := complexParameterPairing F P (lam i)
  let B := Finset.univ.image frequency
  have hr (b : B) : ∃ i : I, frequency i = b.val := by
    obtain ⟨i, _, hi⟩ := Finset.mem_image.mp b.property
    exact ⟨i, hi⟩
  choose rep hrep using hr
  have hinj : Function.Injective rep := by
    intro b c hbc
    exact Subtype.ext ((hrep b).symm.trans ((congrArg frequency hbc).trans (hrep c)))
  obtain ⟨g, hg, he⟩ := h.exists_polynomialOrbit_decomposition fam J (lam ∘ rep) hrep
  let f₀ (i : I) : Points → ℂ := if hi : i ∈ Set.range rep then g hi.choose else 0
  have hf₀ (b : B) : f₀ (rep b) = g b := by
    have h : rep b ∈ Set.range rep := ⟨b, rfl⟩
    simp only [f₀, dite_eq_left h, hinj h.choose_spec]
  refine ⟨f₀, fun i => ?_, ?_⟩
  · by_cases hi : i ∈ Set.range rep
    · simp only [f₀, dite_eq_left hi]
      let b := hi.choose
      have hb : lam (rep b) = lam i := congrArg lam hi.choose_spec
      exact hb ▸ hg b
    · simp only [f₀, dite_eq_right hi]
      intro x
      exact ⟨0, Submodule.zero_mem _, fun _ _ => by simp [StandardParabolicFamily.unnormalizedAction]⟩
  · calc
      f = ∑ b : B, g b := he
      _ = ∑ b : B, f₀ (rep b) := by simp only [hf₀]
      _ = ∑ i ∈ (Finset.univ : Finset B).image rep, f₀ i := (Finset.sum_image hinj.injOn).symm
      _ = ∑ i, f₀ i := by
        apply Finset.sum_subset (Finset.subset_univ _)
        intro i _ hi
        exact dite_eq_right (fun h => hi (Finset.mem_image.mpr ⟨h.choose, Finset.mem_univ _, h.choose_spec⟩))

/-- Split profiles are stable under right translation, which changes
only the base point of each split orbit. -/
theorem HasSplitOrbitProfile.rightTranslate {S : Finset (V →ₗ[ℝ] ℂ)} {n : ℕ}
    {f : Points → ℂ} (h : fam.HasSplitOrbitProfile J S n f) (s : Points) :
    fam.HasSplitOrbitProfile J S n (fun g => f (g * s)) := by
  intro g
  obtain ⟨p, hp⟩ := h (g * s)
  exact ⟨p, fun a => by simpa only [mul_assoc] using hp a⟩

/-- Fixed finite linear combinations preserve the common split profile
space. -/
theorem hasSplitOrbitProfile_sum {S : Finset (V →ₗ[ℝ] ℂ)} {n : ℕ}
    {I : Type*} (s : Finset I) (r : I → ℂ) (f : I → Points → ℂ)
    (h : ∀ i ∈ s, fam.HasSplitOrbitProfile J S n (f i)) :
    fam.HasSplitOrbitProfile J S n (fun g => ∑ i ∈ s, r i * f i g) := by
  intro g
  choose p hp using fun i : s => h i.val i.property g
  refine ⟨∑ i : s, r i.val • p i, fun a => ?_⟩
  change (∑ i ∈ s, r i * f i (incl a.val * g)) = _
  rw [← Finset.sum_coe_sort s]
  simp only [map_sum, Finset.sum_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [hp i a, map_smul]
  rfl

set_option maxHeartbeats 1300000 in
/-- Actual right archimedean derivative words preserve the split profile
space of an adelic smooth function. -/
theorem HasSplitOrbitProfile.adelicIteratedDirectionalValue {S : Finset (V →ₗ[ℝ] ℂ)} {n : ℕ}
    {f : Points → ℂ} (h : fam.HasSplitOrbitProfile J S n f) (hf : IsAdelicSmoothFunction F G f)
    {d : ℕ} (hsmooth : SmoothOfRelativeDimension d G.X.hom) (w : List (smoothModel F d)) :
    fam.HasSplitOrbitProfile J S n (adelicIteratedDirectionalValue hsmooth w f) := by
  induction w with
  | nil => simpa only [adelicIteratedDirectionalValue_nil] using h
  | cons X w ih =>
    obtain ⟨c, ε, _, hε, hc0, _, _, hder⟩ := exists_ambientDirectionalCurve hsmooth X
    exact HasSplitOrbitProfile.hasDerivAt fam J (fun t => ih.rightTranslate fam J (c t)) (fun g => by
      simpa only [hc0, mul_one] using hder f hf w g 0 (Metric.mem_ball_self hε))

end Langlands.Global.StandardParabolicFamily

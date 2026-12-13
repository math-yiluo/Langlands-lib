import Langlands.Analysis.LogarithmicSeriesUniqueness
import Langlands.Representation.RealReductive.ChamberFaceAbsoluteSeries
import Langlands.Representation.RealReductive.CoefficientSeriesRegrouping

/-! # Polynomial coefficients of the face continuation -/

noncomputable section

open Set MvPolynomial
open scoped Classical
open Langlands.Analysis

set_option autoImplicit false

namespace Langlands.RealReductive.ParabolicPair

private def periodBinomial {ι : Type*} (i : ι) (n : ℕ) : MvPolynomial ι ℂ :=
  C (n.factorial : ℂ)⁻¹ *
    ∏ k ∈ Finset.range n, (C (2 * (Real.pi : ℂ) * Complex.I)⁻¹ * X i - C (k : ℂ))

private theorem eval_periodBinomial {ι : Type*} (i : ι) (n : ℕ) (w : ι → ℂ) :
    eval w (periodBinomial i n) = Ring.choose (logarithmicPeriodParameter w i) n := by
  have heval (a : ℂ) (m : ℕ) :
      (descPochhammer ℤ m).smeval a = ∏ k ∈ Finset.range m, (a - (k : ℂ)) := by
    induction m with
    | zero => simp
    | succ m ih =>
      rw [descPochhammer_succ_right, Polynomial.smeval_mul, ih, Finset.prod_range_succ]
      simp [Polynomial.smeval_natCast]
  rw [Ring.choose_eq_smul, heval]
  simp [periodBinomial, logarithmicPeriodParameter, div_eq_mul_inv, mul_comm, smul_eq_mul]

private theorem totalDegree_periodBinomial_le {ι : Type*} (i : ι) (n : ℕ) :
    (periodBinomial i n).totalDegree ≤ n := by
  unfold periodBinomial
  apply (totalDegree_mul _ _).trans
  rw [totalDegree_C, zero_add]
  apply (totalDegree_finsetProd _ _).trans
  calc
    _ ≤ ∑ _k ∈ Finset.range n, 1 := by
      apply Finset.sum_le_sum
      intro k _
      exact (totalDegree_sub_C_le _ _).trans
        ((totalDegree_mul _ _).trans (by simp only [totalDegree_C, totalDegree_X, zero_add, le_rfl]))
    _ = n := by simp

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} (P : ParabolicPair R)
  {I E : Type u} [Fintype I] [NormedAddCommGroup E] [NormedSpace ℂ E]

local notation "Δ" => P.simpleRestrictedRoots

variable (S : Set P.simpleRestrictedRoots)
  {a : I ⊕ P.simpleRestrictedRoots → ℝ} {δ : ℝ} {s : S → ℝ}

local notation "Params" => I ⊕ (Sᶜ : Set Δ)
local notation "U" => P.chamberFaceParameterDomain S a δ
local notation "V" => P.chamberFaceGermTube S a δ
local notation "faceSplit" => P.chamberFaceLogarithmicSplit (I := I) S

/-- Evaluating a face continuation by a family of scalar functionals gives polynomial
coefficients indexed directly by the active exponents. The degree bound is independent
of the functional, and evaluating each polynomial at fixed active coordinates gives
a holomorphic function of the face parameters. -/
def HasChamberFacePolynomialSeries (F : V → E) (s : S → ℝ)
    {X : Type x} (ℓ : X → E →L[ℂ] ℂ) : Prop :=
    ∃ (q : (S → ℂ) → X → (Params → ℂ) → MvPolynomial S ℂ) (D : ℕ),
      (∀ η k p, (q η k p).totalDegree ≤ D) ∧
      HasLogarithmicExponentShiftCover {η | ∃ k p, q η k p ≠ 0} ∧
      (∀ η k w, DifferentiableOn ℂ (fun p => eval w (q η k p)) U) ∧
      ∀ p ∈ U, ∀ w ∈ logarithmicDomain s, ∀ k : X,
        ∃ hz : (faceSplit).symm (p, w) ∈ V,
          let term (η : S → ℂ) := eval w (q η k p) * Complex.exp (∑ i, η i * w i)
          Summable (fun η => ‖term η‖) ∧ HasSum term (ℓ k (F ⟨_, hz⟩))

/-- The active polynomial series with a uniform summable majorant on each
parameter set in a given collection at every fixed active argument and functional. -/
def HasChamberFacePolynomialSeriesOn (F : V → E) (s : S → ℝ)
    {X : Type x} (ℓ : X → E →L[ℂ] ℂ) (𝒦 : Set (Set (Params → ℂ))) : Prop :=
    ∃ (q : (S → ℂ) → X → (Params → ℂ) → MvPolynomial S ℂ) (D : ℕ),
      (∀ η k p, (q η k p).totalDegree ≤ D) ∧
      HasLogarithmicExponentShiftCover {η | ∃ k p, q η k p ≠ 0} ∧
      (∀ η k w, DifferentiableOn ℂ (fun p => eval w (q η k p)) U) ∧
      (∀ p ∈ U, ∀ w ∈ logarithmicDomain s, ∀ k : X,
        ∃ hz : (faceSplit).symm (p, w) ∈ V,
          let term (η : S → ℂ) := eval w (q η k p) * Complex.exp (∑ i, η i * w i)
          Summable (fun η => ‖term η‖) ∧ HasSum term (ℓ k (F ⟨_, hz⟩))) ∧
      ∀ K ∈ 𝒦, ∀ w ∈ logarithmicDomain s, ∀ k : X,
        HasSummableMajorantOn K (fun η p => eval w (q η k p) * Complex.exp (∑ i, η i * w i))

/-- Group the monodromy series by its active exponents and apply the functionals. -/
theorem hasChamberFacePolynomialSeriesOn_of_logarithmicSeriesOn [DecidableEq S]
    {𝒦 : Set (Set (Params → ℂ))} {F : V → E} (hF : P.HasChamberFaceLogarithmicSeriesOn S F s 𝒦)
    {X : Type x} (ℓ : X → E →L[ℂ] ℂ) :
    P.HasChamberFacePolynomialSeriesOn S F s ℓ 𝒦 := by
  obtain ⟨J, m, d, c, _hχ, hc, hsum, hmaj⟩ := hF
  let base (χ : J) (i : S) := Complex.log (χ.val i) / (2 * Real.pi * Complex.I) - (m χ : ℂ)
  let freq (j : J × (S → ℕ)) (i : S) := base j.1 i + (j.2 i : ℂ)
  have hfiber (η : S → ℂ) : Finite {j // freq j = η} := by
    refine Finite.of_injective (fun j : {j // freq j = η} => j.val.1) ?_
    intro j j' hj
    change j.val.1 = j'.val.1 at hj
    have h := j.property.trans j'.property.symm
    refine Subtype.ext (Prod.ext hj (funext fun i => Nat.cast_injective (R := ℂ) ?_))
    have hi := congrFun h i
    change base j.val.1 i + (j.val.2 i : ℂ) = base j'.val.1 i + (j'.val.2 i : ℂ) at hi
    rwa [hj, add_right_inj] at hi
  let q₀ (j : J × (S → ℕ)) (k : X) (p : Params → ℂ) : MvPolynomial S ℂ :=
    ∑ t ∈ Fintype.piFinset (fun i => Finset.range (d j.1 i)),
      C (ℓ k (c j.1 t j.2 p)) * ∏ i, periodBinomial i (t i)
  let q (η : S → ℂ) (k : X) (p : Params → ℂ) : MvPolynomial S ℂ :=
    letI := @Fintype.ofFinite _ (hfiber η)
    ∑ j : {j // freq j = η}, q₀ j.val k p
  let D := Finset.univ.sup (fun χ : J => ∑ i, d χ i)
  have hdeg (j : J × (S → ℕ)) (k : X) (p : Params → ℂ) : (q₀ j k p).totalDegree ≤ D := by
    apply (totalDegree_finsetSum_le fun t ht => ?_).trans
      (Finset.le_sup (f := fun χ : J => ∑ i, d χ i) (Finset.mem_univ j.1))
    apply (totalDegree_mul _ _).trans
    rw [totalDegree_C, zero_add]
    apply (totalDegree_finsetProd _ _).trans
    apply Finset.sum_le_sum
    intro i _
    exact (totalDegree_periodBinomial_le i (t i)).trans
      (Finset.mem_range.mp (Fintype.mem_piFinset.mp ht i)).le
  have heval (j : J × (S → ℕ)) (k : X) (p : Params → ℂ) (w : S → ℂ) :
      eval w (q₀ j k p) =
        ∑ t ∈ Fintype.piFinset (fun i => Finset.range (d j.1 i)),
          (ℓ k (c j.1 t j.2 p)) * ∏ i, Ring.choose (logarithmicPeriodParameter w i) (t i) := by
    simp only [q₀, map_sum, map_mul, eval_C, map_prod, eval_periodBinomial]
  let t (k : X) (w : S → ℂ) (p : Params → ℂ) (j : J × (S → ℕ)) := ℓ k (logarithmicSeriesTerm (base j.1) (d j.1)
    (fun b n => c j.1 b n p) j.2 w)
  have ht (k : X) (w : S → ℂ) (p : Params → ℂ) (j : J × (S → ℕ)) :
      t k w p j = eval w (q₀ j k p) * Complex.exp (∑ i, freq j i * w i) := by
    rw [heval]
    simp only [t, logarithmicSeriesTerm, map_smul, map_sum, smul_eq_mul, freq]
    rw [mul_comm, Finset.sum_congr rfl]
    intro b _
    exact mul_comm _ _
  have hgroup (k : X) (w : S → ℂ) (p : Params → ℂ) (η : S → ℂ) :
      eval w (q η k p) * Complex.exp (∑ i, η i * w i) =
        ∑' j : {j // freq j = η}, t k w p j.val := by
    let := hfiber η
    let := Fintype.ofFinite {j // freq j = η}
    rw [tsum_fintype]
    change eval w (∑ j : {j // freq j = η}, q₀ j.val k p) * _ = _
    simp only [map_sum, Finset.sum_mul, ht]
    exact Finset.sum_congr rfl fun j _ => by rw [j.property]
  refine ⟨q, D, ?_, ?_, ?_, ?_, ?_⟩
  · intro η k p
    let := hfiber η
    let := Fintype.ofFinite {j // freq j = η}
    exact totalDegree_finsetSum_le fun j _ => hdeg j.val k p
  · refine ⟨Finset.univ.image base, ?_⟩
    rintro η ⟨k, p, hp⟩
    have hη : η ∈ range freq := by
      by_contra hn
      let : IsEmpty {j // freq j = η} := ⟨fun j => hn ⟨j.val, j.property⟩⟩
      exact hp (by simp [q])
    obtain ⟨j, rfl⟩ := hη
    exact ⟨base j.1, Finset.mem_image_of_mem base (Finset.mem_univ _), j.2, rfl⟩
  · intro η k w
    let := hfiber η
    let := Fintype.ofFinite {j // freq j = η}
    change DifferentiableOn ℂ (fun p => eval w (∑ j : {j // freq j = η}, q₀ j.val k p)) U
    simp only [map_sum, heval]
    exact DifferentiableOn.fun_sum fun j _ =>
      DifferentiableOn.fun_sum fun t _ =>
        ((ℓ k).differentiable.comp_differentiableOn (hc j.val.1 t j.val.2)).mul_const _
  · intro p hp w hw k
    obtain ⟨hz, hst, habs⟩ := hsum p hp w hw
    refine ⟨hz, ?_⟩
    have habs' : Summable fun j => ‖t k w p j‖ :=
      (habs.mul_left ‖ℓ k‖).of_nonneg_of_le (fun _ => norm_nonneg _)
        (fun j => (ℓ k).le_opNorm _)
    have hst' : HasSum (t k w p) (ℓ k (F ⟨_, hz⟩)) := (ℓ k).hasSum hst
    simp only [hgroup]
    exact ⟨CoefficientExpansion.summable_norm_tsum_fiberwise habs' freq,
      hst'.tsum_fiberwise freq⟩
  · intro K hK w hw k
    obtain ⟨b, hb, hbound⟩ := hmaj K hK w hw
    have hb' := hb.mul_left ‖ℓ k‖
    refine ⟨_, (hb'.hasSum.tsum_fiberwise freq).summable, fun η p hp => ?_⟩
    simp only [hgroup]
    have ht' (j : J × (S → ℕ)) : ‖t k w p j‖ ≤ ‖ℓ k‖ * b j :=
      ((ℓ k).le_opNorm _).trans (mul_le_mul_of_nonneg_left (hbound j p hp) (norm_nonneg _))
    have habs := hb'.of_nonneg_of_le (fun _ => norm_nonneg _) ht'
    exact (norm_tsum_le_tsum_norm (habs.subtype (freq ⁻¹' {η}))).trans
      ((habs.subtype (freq ⁻¹' {η})).tsum_le_tsum (fun j => ht' j.val) (hb'.subtype _))

/-- Group the monodromy series by its active exponents and apply the functionals. -/
theorem hasChamberFacePolynomialSeries_of_logarithmicSeries [DecidableEq S]
    {F : V → E} (hF : P.HasChamberFaceLogarithmicSeries S F s)
    {X : Type x} (ℓ : X → E →L[ℂ] ℂ) :
    P.HasChamberFacePolynomialSeries S F s ℓ := by
  obtain ⟨J, m, d, c, hχ, hc, hsum⟩ := hF
  have h : P.HasChamberFaceLogarithmicSeriesOn S F s ∅ :=
    ⟨J, m, d, c, hχ, hc, hsum, fun _ h => False.elim h⟩
  obtain ⟨q, D, hD, hshift, hcont, hcs, _⟩ :=
    P.hasChamberFacePolynomialSeriesOn_of_logarithmicSeriesOn S h ℓ
  exact ⟨q, D, hD, hshift, hcont, hcs⟩

end Langlands.RealReductive.ParabolicPair

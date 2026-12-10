import Langlands.Analysis.VandermondeLeadingTerm
import Langlands.Shimura.PEL.HarrisNormOneCartanShift
import Batteries.Tactic.OpenPrivate

/-! # Local comparison of split Cartan profiles and translated characters -/

noncomputable section

open NumberField Algebra NormedSpace Filter Set Matrix
open Langlands.Analysis
open scoped Classical Matrix.Norms.Operator Topology

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.Shimura.KottwitzReal

universe u v w

variable {E : Type u} {F : Type v} {A : Type w}
  [Field E] [NumberField E] [IsTotallyReal E]
  [Field F] [NumberField F] [IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Ring A] [Algebra E A] [Algebra F A] [IsScalarTower E F A]
  [Algebra ℚ A] [IsScalarTower ℚ E A]
  {n : ℕ} (D : CentralSimpleUnitaryData E F A n)
  {Φ : (E →+* ℝ) → (F →+* ℂ)} (C : HarrisSignatureCharts D.toSecondKindInvolution n Φ)

local notation "G₁" => ↥(normOne D.rationalInvolution)
local notation "I" => E →+* ℝ
local notation "Mat" => Matrix (Fin n) (Fin n) ℂ
local notation "M" => (I → Mat)
local notation "𝔧" => normOneMatrixLie D C
local notation "ρ" => normOneMatrixRealization D C
local notation "δ" => normOneConjugatedMatrixRealization D C
local notation "exp₁" => harrisNormOneMatrixExponential D C

private local instance : TopologicalSpace M :=
  (inferInstance : PseudoMetricSpace M).toUniformSpace.toTopologicalSpace

open private diagonal_realization_inv from Langlands.Shimura.PEL.HarrisNormOneMatrixCartanConjugation

/-- In a complex diagonalization, regularity means distinct eigenvalues
in every factor. -/
theorem isRegularSemisimple_iff_injective_normOneDiagonal (g : G₁) (s : Mˣ)
    (z : I → Fin n → ℂ) (hz : δ s g = fun v => diagonal (z v)) :
    IsRegularSemisimple D C g.val ↔ ∀ v, Function.Injective (z v) := by
  have hr (v : I) : (pointMatrices D C g.val v).charpoly.roots =
      Finset.univ.val.map (z v) := by
    let q := MulEquiv.piUnits s v
    rw [normOneConjugatedMatrixRealization_apply] at hz
    have hdiag : (q : Mat) * pointMatrices D C g.val v * ((q⁻¹ : Matˣ) : Mat) =
        diagonal (z v) := congrFun hz v
    apply charpoly_roots_eq_of_mul_eq_diagonal _ q⁻¹
    rw [← hdiag, ← mul_assoc, ← mul_assoc, ← Units.val_mul, inv_mul_cancel, Units.val_one, one_mul]
  constructor
  · intro h v i j hij
    have hv := h v
    rw [hr] at hv
    exact Multiset.inj_on_of_nodup_map hv i (Finset.mem_univ i) j (Finset.mem_univ j) hij
  · intro h v
    change (pointMatrices D C g.val v).charpoly.roots.Nodup
    rw [hr]
    exact Multiset.Nodup.map (h v) Finset.univ.nodup

/-- A split Cartan profile can be compared on a fixed neighborhood with the
character translated by the split ray, through a shift tending to the given
phase and a discriminant factor with a nonzero leading term. -/
def HarrisNormOneSplitLocalComparisonStatement : Prop :=
  ∀ (m : ℕ) (X : (Fin (m + 1) → ℝ) →ₗ[ℝ] 𝔧) (b : G₁),
    (m + 1 = Fintype.card I * n) → Function.Injective X →
    (∀ x y, Commute (X x : M) (X y : M)) → (∀ x, Commute (ρ b) (X x : M)) →
    let τ (x : Fin (m + 1) → ℝ) := b * exp₁ (X x)
    ∀ (a : ℝ → G₁) (s : Mˣ) (k : I → Fin n → ℤ)
      (z : I → Fin n → (Fin m → ℝ) → ℂ),
      (∀ t x, a t * τ x = τ (Fin.cons (t + x 0) (Fin.tail x))) →
      (∀ t, δ s (a t) = fun v => diagonal (fun i => (Real.exp (k v i * t) : ℂ))) →
      (∀ x, δ s (τ (Fin.cons 0 x)) = fun v => diagonal (fun i => z v i x)) →
      (∀ v i, Continuous (z v i)) →
      ∀ (Θ : G₁ → ℂ) (profile : ℝ → (Fin m → ℝ) → ℂ),
      (∀ g h : G₁, IsRegularSemisimple D C g.val → IsConj g h → Θ g = Θ h) →
      (∀ t x, profile t x =
        (∏ v, (vandermonde (fun i => (Real.exp (k v i * t) : ℂ) * z v i x)).det) *
          Θ (τ (Fin.cons t x))) →
      ∀ U : Set (Fin m → ℝ), IsOpen U →
      (∀ t : ℝ, 0 < t → ∀ x ∈ U, IsRegularSemisimple D C (τ (Fin.cons t x)).val) →
      ∀ x₀ ∈ U, ∃ (y₀ : G₁) (shift : ℝ × G₁ → ℝ × (Fin m → ℝ))
          (B : ℝ × G₁ → ℂ) (B₀ : ℂ),
        Tendsto shift (atTop ×ˢ 𝓝 y₀) (𝓝 (0, x₀)) ∧ B₀ ≠ 0 ∧
        Tendsto B (atTop ×ˢ 𝓝 y₀) (𝓝 B₀) ∧
        ∀ᶠ p in atTop ×ˢ 𝓝 y₀, profile (p.1 + (shift p).1) (shift p).2 =
          (Real.exp (vandermondeLeadingWeight k * p.1) : ℂ) * B p * Θ (a p.1 * p.2)

theorem harrisNormOneSplitLocalComparison : HarrisNormOneSplitLocalComparisonStatement D C := by
  intro m X b hm hinj hX hb τ a s k z hτ ha hz hzc Θ profile hΘ hprofile U hU hreg x₀ hx₀
  have hτ' (t : ℝ) (x : Fin m → ℝ) : τ (Fin.cons t x) = a t * τ (Fin.cons 0 x) := by
    rw [hτ]
    simp
  have hcomm (q x : Fin (m + 1) → ℝ) : Commute (ρ (τ q)) (X x : M) := by
    change Commute (ρ (b * exp₁ (X q))) (X x : M)
    rw [map_mul, normOneMatrixRealization_exponential]
    exact (hb x).mul_left ((hX q x).exp_left)
  have hreg₁ := hreg 1 zero_lt_one x₀ hx₀
  obtain ⟨y₀, W, u, hW, hW₀, hu, hu₀, hconj⟩ :=
    harrisNormOneCartanShift D C (m + 1) X b (Fin.cons 0 x₀) hm hinj hX a s k
      (fun v i => z v i x₀) ha (hz x₀) (by rwa [← hτ' 1 x₀])
      (fun x => by rw [← hτ' 1 x₀]; exact hcomm _ x)
  have hdiag : δ s (τ (Fin.cons 1 x₀)) =
      fun v => diagonal (fun i => (Real.exp (k v i * 1) : ℂ) * z v i x₀) := by
    rw [hτ', map_mul, ha, hz]
    funext v
    exact diagonal_mul_diagonal _ _
  have hne (v : I) (i : Fin n) : z v i x₀ ≠ 0 :=
    (diagonal_realization_inv D C s (τ (Fin.cons 0 x₀)) _ (hz x₀)).1 v i
  have hdistinct (v : I) (i j : Fin n) (hij : i ≠ j) (hk : k v i = k v j) :
      z v i x₀ ≠ z v j x₀ := by
    have hv := (isRegularSemisimple_iff_injective_normOneDiagonal D C _ s _ hdiag).mp hreg₁ v
    exact fun he => hij (hv (by dsimp only; rw [hk, he]))
  obtain ⟨B, hB, hB₀, hfactor⟩ := vandermondeLeadingTerm n k z x₀ hzc hne hdistinct
  let L : Filter (ℝ × G₁) := atTop ×ˢ 𝓝 y₀
  let q (p : ℝ × G₁) : ℝ × G₁ := (Real.exp (-p.1), p.2)
  have hq : Tendsto q L (𝓝 (0, y₀)) :=
    (Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_fst).prodMk_nhds tendsto_snd
  have hul : Tendsto (u ∘ q) L (𝓝 (0 : Fin (m + 1) → ℝ)) := by
    rw [← hu₀]
    exact ((hu.continuousAt (hW.mem_nhds hW₀)).tendsto).comp hq
  let shift (p : ℝ × G₁) : ℝ × (Fin m → ℝ) :=
    (u (q p) 0, fun j => x₀ j + u (q p) j.succ)
  have hshift₁ : Tendsto (fun p => (shift p).1) L (𝓝 0) :=
    (continuous_apply (0 : Fin (m + 1))).continuousAt.tendsto.comp hul
  have hshift₂ : Tendsto (fun p => (shift p).2) L (𝓝 x₀) := by
    rw [tendsto_pi_nhds]
    intro j
    have h := ((continuous_apply j.succ).continuousAt.tendsto.comp hul).const_add (x₀ j)
    change Tendsto (fun p => (shift p).2 j) L (𝓝 (x₀ j + (0 : Fin (m + 1) → ℝ) j.succ)) at h
    simpa only [add_zero, Pi.zero_apply] using h
  let e (p : ℝ × G₁) : ℂ := (Real.exp (vandermondeLeadingWeight k * (shift p).1) : ℂ)
  have hel : Tendsto e L (𝓝 1) := by
    have h : Continuous (fun t : ℝ => (Real.exp (vandermondeLeadingWeight k * t) : ℂ)) :=
      Complex.continuous_ofReal.comp (Real.continuous_exp.comp (continuous_const.mul continuous_id))
    have ht := (h.tendsto 0).comp hshift₁
    change Tendsto e L (𝓝 (Real.exp (vandermondeLeadingWeight k * 0) : ℂ)) at ht
    simpa only [mul_zero, Real.exp_zero, Complex.ofReal_one] using ht
  let t (p : ℝ × G₁) : ℝ := p.1 + (shift p).1
  have ht : Tendsto t L atTop := tendsto_fst.atTop_add hshift₁
  let factor (p : ℝ × G₁) : ℂ := e p * B (Real.exp (-(t p)), (shift p).2)
  have hlim : Tendsto factor L (𝓝 (B (0, x₀))) := by
    have h := (hB.tendsto (0, x₀)).comp
      ((Real.tendsto_exp_neg_atTop_nhds_zero.comp ht).prodMk_nhds hshift₂)
    simpa only [factor, Function.comp_apply, one_mul] using hel.mul h
  refine ⟨y₀, shift, factor, B (0, x₀), hshift₁.prodMk_nhds hshift₂, hB₀, hlim, ?_⟩
  filter_upwards [hq.eventually (hW.mem_nhds hW₀), ht.eventually_gt_atTop 0,
    hshift₂.eventually (hU.mem_nhds hx₀)] with p hp htp hxp
  have hc := hconj (q p) hp p.1 rfl
  have hpar : a p.1 * τ (Fin.cons 0 x₀ + u (q p)) = τ (Fin.cons (t p) (shift p).2) := by
    rw [hτ]
    apply congrArg τ
    refine congrArg₂ Fin.cons ?_ ?_
    · simp [shift, t]
    · funext j
      simp [shift, Fin.tail, Pi.add_apply]
  rw [hpar] at hc
  have hchar := hΘ _ _ (hreg _ htp _ hxp) hc
  change profile (t p) (shift p).2 =
    (Real.exp (vandermondeLeadingWeight k * p.1) : ℂ) * factor p * Θ (a p.1 * p.2)
  rw [hprofile, hfactor, hchar]
  simp only [factor, e, t, q, mul_add, Real.exp_add, Complex.ofReal_mul, mul_assoc]

end Langlands.Shimura.KottwitzReal

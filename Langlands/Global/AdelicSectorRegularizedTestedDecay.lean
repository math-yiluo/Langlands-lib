import Langlands.Global.AdelicAffineRegularizedTestedDecay
import Langlands.Global.AdelicTruncationSectorGeometry
import Langlands.Global.AdelicCharacteristicTruncationExhaustion

/-! # Tested decay of regularized sums with truncation weights on a sector

Delorme's Lemma 7.6 (P. Delorme, *On the spectral theorem of Langlands*, Adv. Math. 426 (2023),
109107, journal p. 32) says that the regularized pairing `ω^T`, tested against a smooth compactly
supported function, tends to zero as `T` tends to infinity in the sector
`d_{P_0}(T) ≥ δ ‖T‖`. The Fourier step for abstract finite regularized sums is
`AffineRegularizedTestedDecayStatement` (module `Langlands.Global.AdelicAffineRegularizedTestedDecay`),
whose phase growth is a hypothesis. This file supplies that hypothesis when the weights are the
coordinates `ϖ_α(T)` (`weightCoordinate`) of the truncation parameter relative to standard
indices with nonempty `Δ_Q` and `T` runs in `truncationSector`:

* `isClosed_truncationSector`: the sector is closed;
* `exists_weightCoordinate_sector_lower`: on the sector, `c ‖t‖ ≤ ϖ_α(T)` for some `c > 0`;
* `exists_weightCoordinate_upper`: `|ϖ_α(T)| ≤ B ‖t‖` everywhere;
* `SectorRegularizedTestedDecayStatement`, proved by `sectorRegularizedTestedDecay`: the tested
  regularized sum with these weights tends to zero along the sector. -/

noncomputable section

open CategoryTheory AlgebraicGeometry TensorProduct Set Filter MeasureTheory
open scoped CategoryTheory.MonObj TensorProduct ContDiff Topology

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace ImaginaryAxis

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)
  {m : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ))

local notation "Idx" => StandardIndex F G fam.i fam.ν

omit [NumberField F] in
/-- The truncation sector is closed. -/
theorem isClosed_truncationSector (δ : ℝ) : IsClosed (fam.truncationSector eT δ) := by
  have h1 : IsClosed ((fam.coroots.realCorootSpan.comap eT.symm.toLinearMap :
      Submodule ℝ (Fin m → ℝ)) : Set (Fin m → ℝ)) :=
    Submodule.closed_of_finiteDimensional _
  have h2 : ∀ α ∈ simpleRelativeRoots fam.i fam.ν,
      IsClosed {t : Fin m → ℝ | δ * ‖t‖ ≤ eval fam.T α (eT.symm t)} := by
    intro α _
    have hL : Continuous ((eval fam.T α).comp eT.symm.toLinearMap) :=
      LinearMap.continuous_of_finiteDimensional _
    exact isClosed_le (continuous_const.mul continuous_norm) hL
  have heq : fam.truncationSector eT δ =
      ((fam.coroots.realCorootSpan.comap eT.symm.toLinearMap : Submodule ℝ (Fin m → ℝ)) :
        Set (Fin m → ℝ)) ∩
      ⋂ α ∈ simpleRelativeRoots fam.i fam.ν,
        {t : Fin m → ℝ | δ * ‖t‖ ≤ eval fam.T α (eT.symm t)} := by
    ext t
    simp only [truncationSector, mem_ofPred_eq, mem_inter_iff, mem_iInter, SetLike.mem_coe,
      Submodule.mem_comap, LinearEquiv.coe_coe]
  rw [heq]
  exact h1.inter (isClosed_biInter h2)

omit [NumberField F] in
private theorem weightCoordinate_smul (Q : Idx) (α : fam.relativeSimpleRoots Q) (r : ℝ)
    (t : Fin m → ℝ) :
    fam.weightCoordinate Q (eT.symm (r • t)) α = r * fam.weightCoordinate Q (eT.symm t) α := by
  unfold weightCoordinate
  rw [map_smul, map_smul, smul_eq_mul]

omit [NumberField F] in
private theorem weightCoordinate_zero (Q : Idx) (α : fam.relativeSimpleRoots Q) :
    fam.weightCoordinate Q (eT.symm 0) α = 0 := by
  simpa using fam.weightCoordinate_smul eT Q α 0 0

omit [NumberField F] in
private theorem continuous_weightCoordinate (Q : Idx) (α : fam.relativeSimpleRoots Q) :
    Continuous fun t : Fin m → ℝ => fam.weightCoordinate Q (eT.symm t) α := by
  unfold weightCoordinate
  exact LinearMap.continuous_of_finiteDimensional
    ((ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots
      (ArthurTruncation.simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
        Set (characterLattice fam.T)) α).comp eT.symm.toLinearMap)

omit [NumberField F] in
/-- On the truncation sector the weight coordinates grow at least linearly in the norm. -/
theorem exists_weightCoordinate_sector_lower {δ : ℝ} (hδ : 0 < δ) (Q : Idx)
    (α : fam.relativeSimpleRoots Q) :
    ∃ c : ℝ, 0 < c ∧ ∀ t ∈ fam.truncationSector eT δ,
      c * ‖t‖ ≤ fam.weightCoordinate Q (eT.symm t) α := by
  classical
  let g := fun t : Fin m → ℝ => fam.weightCoordinate Q (eT.symm t) α
  let S := fam.truncationSector eT δ ∩ Metric.sphere (0 : Fin m → ℝ) 1
  have hS : IsCompact S := (isCompact_sphere (0 : Fin m → ℝ) 1).inter_left
    (fam.isClosed_truncationSector eT δ)
  have hpos : ∀ u ∈ S, 0 < g u := by
    rintro u ⟨hu, hu1⟩
    have hnorm : ‖u‖ = 1 := by simpa using hu1
    have hv : ∀ β ∈ ArthurTruncation.simpleFinset fam.ν fam.connectedReductive fam.maximalSplit,
        0 < eval fam.T β (eT.symm u) := by
      intro β hβ
      have hβ' := (ArthurTruncation.mem_simpleFinset fam.connectedReductive
        fam.maximalSplit).mp hβ
      have h := hu.2 β hβ'
      rw [hnorm, mul_one] at h
      exact hδ.trans_le h
    have hα := (Finset.mem_filter.mp α.2).1
    exact ArthurTruncation.characteristicWeight_pos fam.connectedReductive fam.maximalSplit
      fam.coroots fam.generic hv hα
  have hscale : ∀ t ∈ fam.truncationSector eT δ, t ≠ 0 → ‖t‖⁻¹ • t ∈ S := by
    intro t ht ht0
    have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
    refine ⟨fam.smul_mem_truncationSector eT ht (inv_pos.mpr hn), ?_⟩
    rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
  rcases S.eq_empty_or_nonempty with hSe | hSne
  · refine ⟨1, one_pos, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [norm_zero, mul_zero, fam.weightCoordinate_zero eT]
    · exact absurd (hscale t ht ht0) (hSe ▸ notMem_empty _)
  · obtain ⟨u₀, hu₀, hmin⟩ := hS.exists_isMinOn hSne
      (fam.continuous_weightCoordinate eT Q α).continuousOn
    refine ⟨g u₀, hpos u₀ hu₀, fun t ht => ?_⟩
    by_cases ht0 : t = 0
    · subst ht0
      rw [norm_zero, mul_zero, fam.weightCoordinate_zero eT]
    · have hn : 0 < ‖t‖ := norm_pos_iff.mpr ht0
      have hu := hmin (hscale t ht ht0)
      have heq : g t = ‖t‖ * g (‖t‖⁻¹ • t) := by
        simp only [g]
        rw [fam.weightCoordinate_smul eT, ← mul_assoc, mul_inv_cancel₀ hn.ne', one_mul]
      change g t ≥ _
      rw [heq, mul_comm (g u₀)]
      exact mul_le_mul_of_nonneg_left hu hn.le

omit [NumberField F] in
/-- The weight coordinates are bounded by a multiple of the norm. -/
theorem exists_weightCoordinate_upper (Q : Idx) (α : fam.relativeSimpleRoots Q) :
    ∃ B : ℝ, ∀ t : Fin m → ℝ, |fam.weightCoordinate Q (eT.symm t) α| ≤ B * ‖t‖ := by
  let L : (Fin m → ℝ) →L[ℝ] ℝ := LinearMap.toContinuousLinearMap
    ((ArthurRelative.weight fam.connectedReductive fam.maximalSplit fam.ν fam.coroots
      (ArthurTruncation.simpleFinset fam.ν fam.connectedReductive fam.maximalSplit :
        Set (characterLattice fam.T)) α).comp eT.symm.toLinearMap)
  refine ⟨‖L‖, fun t => ?_⟩
  have h := L.le_opNorm t
  rw [Real.norm_eq_abs] at h
  exact h

/-- **Tested decay of finite regularized sums with truncation weights on a sector** (the
Riemann–Lebesgue step of Delorme 2023, Lemma 7.6, for the weights of the regularized pairing).
Let `q : I → Idx` index finitely many terms, each with a nonempty set of relative simple roots
`Δ_{q i}`, and let `f T s` be the finite regularized sum `affineRegularizedSum a c t p s` with
affine coroot data `a i α s = lin i α s + b i α` and weights the coordinates
`t i α = ϖ_α(T)` (`weightCoordinate (q i) T α`) of `T` relative to `q i`. Assume that the
complex-linear parts are real on real vectors, the constants are purely imaginary, the
coefficients `c i` are holomorphic on an open set `W`, and for every `i` some real vector `x`
has `0 < Re (lin i α x)` for all `α`. If the imaginary slice maps `U₀` into `W` and off the
hyperplanes `a i α = 0`, then for every `δ > 0` and every smooth compactly supported real `β`
with topological support in `U₀`, `∫ x, β x • f (eT.symm t) (i x)` tends to zero as `‖t‖ → ∞`
inside the truncation sector `fam.truncationSector eT δ`. -/
def SectorRegularizedTestedDecayStatement : Prop :=
  ∀ {m n : ℕ} (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ)) {I : Type*} [Fintype I] (q : I → Idx)
    (lin : ∀ i, fam.relativeSimpleRoots (q i) → (Fin n → ℂ) →ₗ[ℂ] ℂ)
    (b : ∀ i, fam.relativeSimpleRoots (q i) → ℂ) (c : I → (Fin n → ℂ) → ℂ)
    (p : ∀ i, MvPolynomial (fam.relativeSimpleRoots (q i)) ℂ) (W : Set (Fin n → ℂ))
    (U₀ : Set (Fin n → ℝ)),
    let a (i : I) (α : fam.relativeSimpleRoots (q i)) (s : Fin n → ℂ) := lin i α s + b i α
    let f (T : V fam.T) (s : Fin n → ℂ) :=
      affineRegularizedSum a c (fun i α => fam.weightCoordinate (q i) T α) p s
    IsOpen W → (∀ i, DifferentiableOn ℂ (c i) W) →
    (∀ i α (x : Fin n → ℝ), (lin i α (fun j => (x j : ℂ))).im = 0) →
    (∀ i α, (b i α).re = 0) →
    (∀ i, (fam.relativeSimpleRoots (q i)).Nonempty) →
    (∀ i, ∃ x : Fin n → ℝ, ∀ α, 0 < (lin i α (fun j => (x j : ℂ))).re) →
    (∀ x ∈ U₀, imaginarySlice x ∈ W ∧ ∀ i α, a i α (imaginarySlice x) ≠ 0) →
    ∀ δ : ℝ, 0 < δ → ∀ β : (Fin n → ℝ) → ℝ, ContDiff ℝ ∞ β → HasCompactSupport β →
      tsupport β ⊆ U₀ →
      Tendsto (fun t => ∫ x, β x • f (eT.symm t) (imaginarySlice x))
        (comap (fun t : Fin m → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)) (𝓝 0)

omit [NumberField F] in
/-- The weights grow linearly on the sector (`exists_weightCoordinate_sector_lower`) and are
bounded linearly everywhere (`exists_weightCoordinate_upper`); a rescaled positive direction for
the linear parts gives the oscillation lower bound, and `affineRegularizedTestedDecay` applies
with the sup norm as scale. -/
theorem sectorRegularizedTestedDecay : fam.SectorRegularizedTestedDecayStatement := by
  classical
  intro m n eT I _ q lin b c p W U₀ a f hW hc hreal hb hne hpos hU₀ δ hδ β hβ hβc hβU
  let l := comap (fun t : Fin m → ℝ => ‖t‖) atTop ⊓ 𝓟 (fam.truncationSector eT δ)
  have hsector : ∀ᶠ t in l, t ∈ fam.truncationSector eT δ :=
    (eventually_principal.mpr (subset_rfl : fam.truncationSector eT δ ⊆ _)).filter_mono
      inf_le_right
  choose Bu hBu using fun i (α : fam.relativeSimpleRoots (q i)) =>
    fam.exists_weightCoordinate_upper eT (q i) α
  choose cl hcl0 hcl using fun i (α : fam.relativeSimpleRoots (q i)) =>
    fam.exists_weightCoordinate_sector_lower eT hδ (q i) α
  choose x hx using hpos
  choose α₀ hα₀ using hne
  let y (i : I) : Fin n → ℝ := (‖x i‖ + 1)⁻¹ • x i
  have hnx (i : I) : 0 < ‖x i‖ + 1 := by positivity
  have hy (i : I) : ‖y i‖ ≤ 1 := by
    simp only [y]
    rw [norm_smul, Real.norm_eq_abs, abs_inv, abs_of_pos (hnx i), inv_mul_le_iff₀ (hnx i),
      mul_one]
    linarith
  have hlin (i : I) (α : fam.relativeSimpleRoots (q i)) :
      (lin i α (fun j => (y i j : ℂ))).re =
        (‖x i‖ + 1)⁻¹ * (lin i α (fun j => (x i j : ℂ))).re := by
    have hv : (fun j => (y i j : ℂ)) =
        (((‖x i‖ + 1)⁻¹ : ℝ) : ℂ) • (fun j => (x i j : ℂ)) := by
      ext j
      simp [y, Complex.ofReal_mul]
    rw [hv, map_smul, smul_eq_mul, Complex.re_ofReal_mul]
  have hρ (i : I) (α : fam.relativeSimpleRoots (q i)) :
      0 < (lin i α (fun j => (y i j : ℂ))).re := by
    rw [hlin]
    exact mul_pos (inv_pos.mpr (hnx i)) (hx i α)
  let κi (i : I) : ℝ := cl i ⟨α₀ i, hα₀ i⟩ * (lin i ⟨α₀ i, hα₀ i⟩ (fun j => (y i j : ℂ))).re
  have hκi (i : I) : 0 < κi i := mul_pos (hcl0 i _) (hρ i _)
  obtain ⟨κ, hκ, hκle⟩ : ∃ κ : ℝ, 0 < κ ∧ ∀ i, κ ≤ κi i := by
    rcases isEmpty_or_nonempty I with hI | hI
    · exact ⟨1, one_pos, fun i => (IsEmpty.false i).elim⟩
    · obtain ⟨i₀, hi₀⟩ := Finite.exists_min κi
      exact ⟨κi i₀, hκi i₀, hi₀⟩
  refine affineRegularizedTestedDecay (n := n) (σ := fun i => fam.relativeSimpleRoots (q i))
    lin b c p W l (fun t => ‖t‖) (fun t i α => fam.weightCoordinate (q i) (eT.symm t) α) β
    hW hc hreal hb (tendsto_comap.mono_left inf_le_left) ?_ ?_ hβ hβc
    fun z hz => hU₀ z (hβU hz)
  · refine ⟨∑ i, ∑ α, |Bu i α|, Eventually.of_forall fun t i α => ?_⟩
    have hle : Bu i α ≤ ∑ i', ∑ α', |Bu i' α'| :=
      (le_abs_self _).trans ((Finset.single_le_sum (f := fun α' => |Bu i α'|)
        (fun _ _ => abs_nonneg _) (Finset.mem_univ α)).trans
        (Finset.single_le_sum (f := fun i' => ∑ α', |Bu i' α'|)
          (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i)))
    exact (hBu i α t).trans (mul_le_mul_of_nonneg_right hle (norm_nonneg _))
  · refine ⟨κ, hκ, hsector.mono fun t ht i => ⟨y i, hy i, ?_⟩⟩
    let α' : fam.relativeSimpleRoots (q i) := ⟨α₀ i, hα₀ i⟩
    have hterm (α : fam.relativeSimpleRoots (q i)) :
        0 ≤ fam.weightCoordinate (q i) (eT.symm t) α * (lin i α (fun j => (y i j : ℂ))).re :=
      mul_nonneg ((mul_nonneg (hcl0 i α).le (norm_nonneg t)).trans (hcl i α t ht))
        (hρ i α).le
    have hsingle := Finset.single_le_sum
      (f := fun α => fam.weightCoordinate (q i) (eT.symm t) α *
        (lin i α (fun j => (y i j : ℂ))).re) (fun α _ => hterm α) (Finset.mem_univ α')
    have hlow : κi i * ‖t‖ ≤ fam.weightCoordinate (q i) (eT.symm t) α' *
        (lin i α' (fun j => (y i j : ℂ))).re := by
      have h1 := hcl i α' t ht
      have h2 := (hρ i α').le
      calc κi i * ‖t‖ = (cl i α' * ‖t‖) * (lin i α' (fun j => (y i j : ℂ))).re := by
            simp only [κi, α']; ring
        _ ≤ _ := mul_le_mul_of_nonneg_right h1 h2
    calc κ * ‖t‖ ≤ κi i * ‖t‖ := mul_le_mul_of_nonneg_right (hκle i) (norm_nonneg t)
      _ ≤ _ := hlow.trans (hsingle.trans (le_abs_self _))

end Langlands.Global.StandardParabolicFamily

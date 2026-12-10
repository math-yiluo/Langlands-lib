import Langlands.Analysis.Meromorphic.CompactTestJetCurry
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPComplexIntertwiningGammaProduct
import Langlands.Covering.KazhdanPatterson.KPComplexRightJetNormalization

/-! # A length-additive step for complex intertwining jets -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 3200000

namespace Langlands.KazhdanPatterson

open Set TopologicalSpace MeasureTheory
open Langlands.Analysis Langlands.Archimedean Langlands.GeneralLinear Langlands.LocalFactor.Archimedean
open Langlands.Archimedean.ComplexSwapJacquet (chart)
open scoped Matrix.Norms.Operator

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] {r : ℕ}

local notation "Jet" => compactTestJetSpace (F := ℂ)

/-- The compact block that occurs in the adjacent-swap angular chart. -/
def kpComplexIntertwiningAngleBlock {i j : Fin r} (hij : j.val = i.val + 1) (a : ℝ × ℝ) :
    GeneralLinear r ℂ :=
  ComplexBlock.block i.val (by omega) (complexDiskAngleCompact a)

/-- The phase and diagonal sign of the adjacent-swap angular chart. -/
def kpComplexIntertwiningAnglePhase (k : Fin r → ℤ) (i j : Fin r) (a : ℝ × ℝ) : ℂ :=
  (-1 : ℂ) ^ (k i) * polarPhase (k j - k i) a.2

/-- Right translation by the angular block, multiplied by the cutoff and angular phase. -/
def kpComplexIntertwiningAngleFamily {i j : Fin r} (hij : j.val = i.val + 1)
    (k : Fin r → ℤ) (χ : ℝ × ℝ → ℂ) (F : (Fin r → ℂ) → X → GeneralLinear r ℂ → ℂ)
    (s : Fin r → ℂ) (p : (ℝ × ℝ) × X) : GeneralLinear r ℂ → ℂ :=
  (χ p.1 * kpComplexIntertwiningAnglePhase k i j p.1) •
    Whittaker.rightTranslation ℂ (GeneralLinear r ℂ) (kpComplexIntertwiningAngleBlock hij p.1)
      (F s p.2)

/-- A holomorphic family of finite right-variable jets on the strip represents
the reciprocal-gamma multiple of the intertwining integral on its convergence region. -/
def HasKPComplexIntertwiningJetContinuation (n : ℕ) (w : Equiv.Perm (Fin r))
    (k : Fin r → ℤ) (Kx : Compacts X) (q : ℕ)
    (F : (Fin r → ℂ) → X → GeneralLinear r ℂ → ℂ) : Prop :=
  ∃ J : (Fin r → ℂ) → Jet Kx q,
    DifferentiableOn ℂ J (kpComplexIntertwiningStrip n w) ∧
      ∀ s ∈ kpComplexIntertwiningRegion w, ∀ x,
        compactTestJetEval Kx q x (J s) =
          kpComplexIntertwiningGammaProduct n w k s * kpComplexIntertwiningIntegral w (F s x) 1

/-- A holomorphic jet for the shorter integral with a varying angular right argument
gives a holomorphic jet for the length-additive composite. -/
def KPComplexIntertwiningJetStepStatement : Prop :=
  ∀ (n r : ℕ) (_ : 0 < n) (v : Equiv.Perm (Fin r)) (k : Fin r → ℤ)
    {i j : Fin r} (hij : j.val = i.val + 1),
    permutationInversionCount r (Equiv.swap i j * v) =
      permutationInversionCount r (Equiv.swap i j) + permutationInversionCount r v →
    ∀ (Ka : Compacts (ℝ × ℝ)) (Kx : Compacts X) (q : ℕ) (χ : ℝ × ℝ → ℂ),
    (∀ a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi, χ a = 1) →
    ∀ (F : (Fin r → ℂ) → X → GeneralLinear r ℂ → ℂ),
    (∀ s x, F s x ∈ principalSeries ℂ r (kpComplexCharacterFamily k s)) →
    HasKPComplexIntertwiningJetContinuation n v k (Ka ×ˢ Kx) (3 + q)
      (kpComplexIntertwiningAngleFamily hij (k ∘ v.symm) χ F) →
    HasKPComplexIntertwiningJetContinuation n (Equiv.swap i j * v) k Kx q F

theorem kpComplexIntertwiningJetStep : KPComplexIntertwiningJetStepStatement (X := X) := by
  intro n r hn v k i j hij hlen Ka Kx q χ hχ F hF hJ
  let τ := Equiv.swap i j
  let U := kpComplexIntertwiningStrip n (τ * v)
  let k' := k ∘ v.symm
  let δ (s : Fin r → ℂ) := s (v.symm i) - s (v.symm j)
  obtain ⟨J, hJD, hJV⟩ := hJ
  obtain ⟨C, hC⟩ := hasCompactTestJetCurry (F := ℂ) Ka Kx 3 q
  obtain ⟨B, hBD, hBV⟩ :=
    kpComplexRightJetNormalization (X := X) n r k' hij Ka Kx 3 q (by decide)
  have hδ : Differentiable ℂ δ := (differentiable_apply _).sub (differentiable_apply _)
  have hmap : MapsTo δ U {u : ℂ | -1 < u.re} := by
    intro s hs
    have hs' := ((mem_kpComplexIntertwiningStrip_mul hlen n s).mp hs).2
    have hδs : -1 < (n : ℝ) * (δ s).re :=
      (mem_kpComplexIntertwiningStrip_swap n hij (s ∘ v.symm)).mp hs'
    have hn' : 1 ≤ (n : ℝ) := by exact_mod_cast hn
    change -1 < (δ s).re
    by_contra! hle
    have := mul_le_mul_of_nonneg_left hle (Nat.cast_nonneg (α := ℝ) n)
    linarith
  have hCJD : DifferentiableOn ℂ (fun s => C (J s)) U :=
    C.differentiable.comp_differentiableOn
      (hJD.mono fun s hs => ((mem_kpComplexIntertwiningStrip_mul hlen n s).mp hs).1)
  refine ⟨fun s => (2 : ℂ) • B (δ s) (C (J s)), ?_, ?_⟩
  · change DifferentiableOn ℂ ((2 : ℂ) • (fun s => B (δ s) (C (J s)))) U
    exact ((hBD.comp hδ.differentiableOn hmap).clm_apply hCJD).const_smul (2 : ℂ)
  intro s hs x
  obtain ⟨hv, hτ⟩ := mem_kpComplexIntertwiningRegion_of_mul hlen hs
  have hij' : i < j := Fin.lt_def.mpr (by omega)
  have hpos : 0 < (δ s).re := hτ i j hij' (by
    simpa only [Equiv.swap_apply_left, Equiv.swap_apply_right] using hij')
  let R := kpComplexIntertwiningGammaProduct n v k s
  let G (x : X) := R • kpComplexIntertwiningIntegral v (F s x)
  have hG (x : X) : G x ∈ principalSeries ℂ r (kpComplexCharacterFamily k' (s ∘ v.symm)) :=
    Submodule.smul_mem _ _ (kpComplexIntertwiningIntegral_mem_principalSeries hv (hF s x))
  have hangle (a : ℝ × ℝ) (ha : a ∈ Icc 0 (Real.pi / 2) ×ˢ Icc (-Real.pi) Real.pi)
      (y : X) :
      nestedCompactTestJetEval (F := ℂ) Ka Kx 3 q (a, y) (C (J s)) =
        kpComplexIntertwiningAnglePhase k' i j a * G y (kpComplexIntertwiningAngleBlock hij a) := by
    rw [hC, hJV s hv, kpComplexIntertwiningAngleFamily, hχ a ha, one_mul,
      kpComplexIntertwiningIntegral_smul]
    simp only [G, R, Pi.smul_apply, smul_eq_mul]
    rw [kpComplexIntertwiningIntegral_rightTranslation, one_mul]
    ring
  let γ := gammaComplex.denominator (complexSimpleGammaArgument n (k' j - k' i) (δ s))
  calc
    _ = 2 * (γ * ∫ t : ℂ, G x (chart i j hij t)) := by
      rw [map_smul, smul_eq_mul]
      congr 1
      exact hBV (s ∘ v.symm) G hG (C (J s)) hangle hpos x
    _ = γ * kpComplexIntertwiningIntegral τ (G x) 1 := by
      rw [SimpleLineFamily.intertwiningIntegral_swap_apply hij]
      simp only [mul_one]
      ring
    _ = _ := by
      rw [kpComplexIntertwiningGammaProduct_mul hlen, kpComplexIntertwiningGammaProduct_swap _ _ _ hij,
        kpComplexIntertwiningIntegral_mul hlen (hF s x).1.continuous 1
          (integrable_kpComplexIntertwiningIntegrand hs (hF s x) 1)]
      simp only [G, kpComplexIntertwiningIntegral_smul, Pi.smul_apply, smul_eq_mul]
      exact (mul_assoc γ R _).symm

end Langlands.KazhdanPatterson

import Langlands.Representation.RealReductive.InvariantIntegralJumpProfiles
import Langlands.Representation.RealReductive.InvariantIntegralExtensionChart
import Langlands.Representation.RealReductive.InvariantIntegralJumpIdentityReductionStatement

/-! # Compactly supported jump formula in exponential charts -/
open Langlands.Shimura.KottwitzReal

set_option autoImplicit false
noncomputable section
open Filter Topology
open scoped ContDiff
namespace Langlands.RealReductive.Jump
open RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {H H' : LieSubalgebra ℝ R.lieAlgebra}
  (hR : R.IsConnectedRealPoints) (hh : R.IsThetaStableCartan H)
  {P : Finset (H →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem H P)

local notation "E" => R.cartanZeroLieAlgebra H
local notation "E'" => R.cartanZeroLieAlgebra H'
local notation "C" => R.rhoCover H P

private theorem pullLine {W : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W]
    (x : C) (L : W →ₗ[ℝ] E) (F : C → ℂ) (p w : W) :
    lineDeriv ℝ (fun y => F (x * R.rhoCoverExp hR hh hP (L y))) p w =
      R.rhoCoverDerivative H P (L w) F (x * R.rhoCoverExp hR hh hP (L p)) := by
  rw [rhoCoverDerivative_mul_rhoCoverExp hR hh hP, lineDeriv]
  simp only [map_add, map_smul]

variable (hh' : R.IsThetaStableCartan H') {P' : Finset (H' →ₗ[ℝ] ℂ)}
  (hP' : R.IsCartanPositiveSystem H' P')
local notation "C'" => R.rhoCover H' P'

variable (x : R.rhoCover H P) (x' : R.rhoCover H' P') (T : R.cartanZeroLieAlgebra H)
  (V : R.cartanZeroLieAlgebra H') (a : R.cartanZeroLieAlgebra H →ₗ[ℝ] ℝ)
  (κ : R.cartanZeroLieAlgebra H →ₗ[ℝ] R.cartanZeroLieAlgebra H')

/-- The Cayley transform of one derivative in the original Cartan. -/
def twist (z : E) (F : C' → ℂ) : C' → ℂ :=
  R.rhoCoverDerivative H' P' (κ z) F +
    (Complex.I * (a z : ℂ)) • R.rhoCoverDerivative H' P' V F

private def ell : (E × ℝ) →ₗ[ℝ] E where
  toFun p := p.1 - a p.1 • T + p.2 • T
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' t p := by simp [smul_sub, smul_add, mul_smul]

private def spl : (E × ℝ) →ₗ[ℝ] E' where
  toFun p := κ p.1 + p.2 • V
  map_add' p q := by simp only [Prod.fst_add, Prod.snd_add, map_add, add_smul]; abel
  map_smul' t p := by simp [smul_add, mul_smul]

private theorem pairedWord (F : C → ℂ) (S : C' → ℂ) (c : ℂ) (w : List E) (n : ℕ)
    (h : Paired (n + w.length) (fun p => F (x * R.rhoCoverExp hR hh hP (ell T a p)))
      (fun p => c * S (x' * R.rhoCoverExp hR hh' hP' (spl V κ p)))) :
    Paired n (fun p => R.rhoCoverIteratedDerivative H P w F
      (x * R.rhoCoverExp hR hh hP (ell T a p)))
      (fun p => c * w.foldr (twist V a κ) S (x' * R.rhoCoverExp hR hh' hP' (spl V κ p))) := by
  induction w generalizing n with
  | nil => exact h
  | cons z w ih =>
    have hs := (ih (n+1) (by rwa [show n + 1 + w.length = n + (z :: w).length by simp only [List.length_cons]; omega])).step z (a z)
    have ez : ell T a (z, a z) = z := by simp [ell]
    have sz : spl V κ (z, 0) = κ z := by simp [spl]
    have sv : spl V κ (0, 1) = V := by simp [spl]
    have cs (p v : E × ℝ) (B : C' → ℂ) :
        lineDeriv ℝ (fun y => c * B (x' * R.rhoCoverExp hR hh' hP' (spl V κ y))) p v =
        c * R.rhoCoverDerivative H' P' (spl V κ v) B (x' * R.rhoCoverExp hR hh' hP' (spl V κ p)) := by
      rw [← pullLine hR hh' hP', lineDeriv, lineDeriv, deriv_const_mul_field]
    simp only [pullLine hR hh hP, cs, ez, sz, sv] at hs
    simp only [rhoCoverIteratedDerivative, List.foldr_cons, twist, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, mul_add, mul_left_comm c (Complex.I * (a z : ℂ))]
    exact hs

theorem compactLimits (prof : RankOneOrbitalProfileStatement.{u})
    (F : C → ℂ) (S : C' → ℂ) (c : ℂ) (w : List E)
    (hx : x' ∈ R.rhoCoverImaginaryRegularSet H' P')
    (hs : R.IsRhoCoverSmoothOn H' P' (R.rhoCoverImaginaryRegularSet H' P') S)
    (φ : E × (ℝ × ℂ) → ℂ) (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ)
    (h : ∀ᶠ p : E × ℝ in 𝓝 0, p.2 ≠ 0 →
      F (x * R.rhoCoverExp hR hh hP (p.1 - a p.1 • T + p.2 • T)) =
        p.2 • rankOneNormalizedOrbitIntegral 1 (p.2, 0) (fun z => φ (p.1, z)) ∧
      c * S (x' * R.rhoCoverExp hR hh' hP' (κ p.1 + p.2 • V)) =
        |p.2| • rankOneNormalizedOrbitIntegral 1 (0, (|p.2| : ℝ)) (fun z => φ (p.1, z))) :
    ∃ L M : ℂ, Tendsto (fun t : ℝ => R.rhoCoverIteratedDerivative H P w F
        (x * R.rhoCoverExp hR hh hP (t • T))) (𝓝[>] 0) (𝓝 L) ∧
      Tendsto (fun t : ℝ => R.rhoCoverIteratedDerivative H P w F
        (x * R.rhoCoverExp hR hh hP (t • T))) (𝓝[<] 0) (𝓝 M) ∧
      L - M = c * w.foldr (twist V a κ) S x' := by
  obtain ⟨A,D,hA,hD,hprof⟩ := prof E φ hφ hc (0 + w.length)
  have hpair : Paired (0 + w.length) (fun p => F (x * R.rhoCoverExp hR hh hP (ell T a p)))
      (fun p => c * S (x' * R.rhoCoverExp hR hh' hP' (spl V κ p))) := by
    apply paired_of_profiles hA hD
    · have h0 := hs _ hx
      simp only [rhoCoverExtend_rhoCoverCurve hR hh' hP'] at h0
      apply contDiffAt_const.mul
      exact (show ContDiffAt ℝ ∞ (fun Y => S (x' * R.rhoCoverExp hR hh' hP' Y)) (spl V κ 0)
        by rw [map_zero]; exact h0).comp _ (spl V κ).toContinuousLinearMap.contDiff.contDiffAt
    · filter_upwards [h,hprof] with p hp hq ht
      exact ⟨(hp ht).1.trans (hq ht).1,(hp ht).2.trans (hq ht).2⟩
  simpa [ell, spl, rhoCoverExp_zero] using
    (pairedWord hR hh hP hh' hP' x x' T V a κ F S c w 0 hpair).limits

end Langlands.RealReductive.Jump

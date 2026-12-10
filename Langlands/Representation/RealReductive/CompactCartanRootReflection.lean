import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.CompactCartanRootPlane
import Langlands.Representation.RealReductive.EllipticCartanZeroGroup
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-! # The Weyl reflection of a compact imaginary root -/

set_option autoImplicit false

noncomputable section

namespace Langlands.RealReductive.RealReductiveGroup

open NormedSpace

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra}

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

private local instance : IsTopologicalRing (R.lieAlgebra →L[ℝ] R.lieAlgebra) :=
  @NonUnitalSeminormedRing.toIsTopologicalRing _
    (ContinuousLinearMap.toSeminormedRing (𝕜 := ℝ) (E := ↥R.lieAlgebra)).toNonUnitalSeminormedRing

private theorem adjoint_exp_smul_eq_of_hasDerivAt (X : R.lieAlgebra)
    {f : ℝ → R.lieAlgebra} (hf : ∀ t, HasDerivAt f ⁅X, f t⁆ t) (t : ℝ) :
    R.adjoint (R.exp (t • X)) (f 0) = f t := by
  let D := R.continuousAd X
  let v (s : ℝ) := NormedSpace.exp (s • -D) (f s)
  have hv (s : ℝ) : HasDerivAt v 0 s := by
    have h₁ := hasDerivAt_exp_smul_const (-D) s
    have h₂ : HasDerivAt f (D (f s)) s := hf s
    simpa only [v, mul_apply_eq_comp, neg_apply, map_neg, neg_add_cancel, add_neg_cancel]
      using h₁.clm_apply h₂
  have hv₀ : v 0 = f 0 := by simp [v]
  have he := is_const_of_deriv_eq_zero (fun s => (hv s).differentiableAt)
    (fun s => (hv s).deriv) t 0
  have hD : NormedSpace.exp (t • D) * NormedSpace.exp (t • -D) = 1 := by
    let := NormedAlgebra.restrictScalars ℚ ℝ (R.lieAlgebra →L[ℝ] R.lieAlgebra)
    rw [smul_neg, ← NormedSpace.exp_add_of_commute
      (𝔸 := R.lieAlgebra →L[ℝ] R.lieAlgebra) (Commute.refl (t • D)).neg_right,
      add_neg_cancel, NormedSpace.exp_zero]
  have he' := congrArg (NormedSpace.exp (t • D) : R.lieAlgebra →L[ℝ] R.lieAlgebra) he
  rw [hv₀] at he'
  change NormedSpace.exp (t • D) (NormedSpace.exp (t • -D) (f t)) = _ at he'
  rw [← mul_apply_eq_comp, hD, one_apply_eq_self] at he'
  have hscale : R.continuousAd (t • X) = t • D := by
    ext Y
    simp [D, smul_lie]
  rw [R.adjoint_exp_apply, hscale]
  exact he'.symm

/-- Exponential of the compact root-plane vector through the half-turn angle. -/
def compactCartanRootReflectionRepresentative (α : h →ₗ[ℝ] ℂ) (X : R.lieAlgebra) : G :=
  R.exp ((Real.pi /
    Real.sqrt (-(R.lieAlgebraTraceForm X X * (α (R.corootVector h α)).im))) • X)

/-- A compact root-plane vector gives a reflection representative in the zero group. -/
theorem compactCartanRootReflectionRepresentative_mem_zeroGroup
    (α : h →ₗ[ℝ] ℂ) {X : R.lieAlgebra} (hX : X ∈ R.realKAlgebra) :
    R.compactCartanRootReflectionRepresentative α X ∈ R.zeroGroup := by
  apply (R.mem_lieZeroGroup_iff_exp _).mp
  exact R.realKAlgebra_le_lieZeroGroup (R.realKAlgebra.smul_mem _ hX)

private theorem lieAlgebraTraceForm_self_neg {X : R.lieAlgebra}
    (hX : X ∈ R.realKAlgebra) (hX0 : X ≠ 0) :
    R.lieAlgebraTraceForm X X < 0 := by
  rw [← neg_pos, R.lieAlgebraTraceForm_apply, regularTrace_apply]
  exact R.neg_traceForm_self_pos hX hX0

/-- A compact imaginary root has positive pairing with its coroot. -/
theorem rootPairing_self_pos_of_isCompactCartanRootPlane (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) {X Y : R.lieAlgebra}
    (hXY : R.IsCompactCartanRootPlane α X Y) :
    0 < R.rootPairing h α α := by
  obtain ⟨hX, hY, hX0, _, hBracket⟩ := hXY
  let H := R.corootVector h α
  have hH (T : h) : -R.lieAlgebraTraceForm (H : R.lieAlgebra) T = (α T).im := by
    rw [R.lieAlgebraTraceForm_apply, regularTrace_apply]
    exact R.isCorootVector_corootVector h (R.existsUnique_isCorootVector hh α).exists T
  have hH0 : (H : R.lieAlgebra) ≠ 0 := by
    intro he
    apply hα.1.1
    ext T
    exact Complex.ext (hα.2 T) (by simpa [he] using (hH T).symm)
  have hHk : (H : R.lieAlgebra) ∈ R.realKAlgebra := by
    let s := R.lieAlgebraTraceForm X X
    have hs : s < 0 := R.lieAlgebraTraceForm_self_neg hX hX0
    have hm := R.realKAlgebra.smul_mem s⁻¹ (R.realKAlgebra.lie_mem hX hY)
    change ⁅X, Y⁆ = s • (H : R.lieAlgebra) at hBracket
    rwa [hBracket, smul_smul, inv_mul_cancel₀ hs.ne, one_smul] at hm
  change 0 < (α H).im
  rw [← hH H, neg_pos]
  exact R.lieAlgebraTraceForm_self_neg hHk hH0

/-- The half-turn in the real compact root plane restricts to the coroot reflection. -/
theorem adjoint_compactCartanRootReflectionRepresentative (hh : R.IsCartanSubalgebra h)
    {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α) {X Y : R.lieAlgebra}
    (hXY : R.IsCompactCartanRootPlane α X Y) (Z : h) :
    R.adjoint (R.compactCartanRootReflectionRepresentative α X) Z =
      (R.rootReflection h α Z : R.lieAlgebra) := by
  let H := R.corootVector h α
  let a := (α H).im
  let s := R.lieAlgebraTraceForm X X
  have ha : 0 < a := R.rootPairing_self_pos_of_isCompactCartanRootPlane hh hα hXY
  obtain ⟨hX, _, hX0, hLie, hBracket⟩ := hXY
  have hs : s < 0 := R.lieAlgebraTraceForm_self_neg hX hX0
  have hl (T : h) : ⁅X, (T : R.lieAlgebra)⁆ = (α T).im • Y := by
    rw [← lie_skew, (hLie T).1, neg_smul, neg_neg]
  let ω := Real.sqrt (-(s * a))
  have hω : 0 < ω := Real.sqrt_pos.2 (neg_pos.mpr (mul_neg_of_neg_of_pos hs ha))
  have hωsq : ω ^ 2 = -(s * a) := Real.sq_sqrt (neg_nonneg.mpr (mul_nonpos_of_nonpos_of_nonneg
    hs.le ha.le))
  let f (t : ℝ) : R.lieAlgebra :=
    Real.cos (ω * t) • (H : R.lieAlgebra) + (a / ω * Real.sin (ω * t)) • Y
  have hf (t : ℝ) : HasDerivAt f ⁅X, f t⁆ t := by
    have ht : HasDerivAt (fun z : ℝ => ω * z) ω t := by
      simpa using (hasDerivAt_id t).const_mul ω
    have hcos := (Real.hasDerivAt_cos (ω * t)).comp t ht
    have hsin := (Real.hasDerivAt_sin (ω * t)).comp t ht
    have hcoeffH : -Real.sin (ω * t) * ω = (a / ω * Real.sin (ω * t)) * s := by
      field_simp [hω.ne']
      calc
        _ = -(ω ^ 2) * Real.sin (ω * t) := by ring
        _ = _ := by rw [hωsq]; ring
    have hcoeffY : Real.cos (ω * t) * a = a / ω * (Real.cos (ω * t) * ω) := by
      field_simp [hω.ne']
    change ⁅X, Y⁆ = s • (H : R.lieAlgebra) at hBracket
    have hlH : ⁅X, (H : R.lieAlgebra)⁆ = a • Y := hl H
    have hDeriv : HasDerivAt f ((-Real.sin (ω * t) * ω) • (H : R.lieAlgebra) +
        (a / ω * (Real.cos (ω * t) * ω)) • Y) t :=
      (hcos.smul_const (H : R.lieAlgebra)).add ((hsin.const_mul (a / ω)).smul_const Y)
    have hVelocity : ⁅X, f t⁆ = (-Real.sin (ω * t) * ω) • (H : R.lieAlgebra) +
        (a / ω * (Real.cos (ω * t) * ω)) • Y := by
      dsimp only [f]
      rw [lie_add X, lie_smul, lie_smul, hlH, hBracket, smul_smul, smul_smul,
        hcoeffY, ← hcoeffH, add_comm]
    rwa [hVelocity]
  have htime : ω * (Real.pi / ω) = Real.pi := by field_simp [hω.ne']
  have hneg : R.adjoint (R.compactCartanRootReflectionRepresentative α X) H = -↑H := by
    change R.adjoint (R.exp ((Real.pi / ω) • X)) H = -↑H
    simpa [f, htime] using R.adjoint_exp_smul_eq_of_hasDerivAt X hf (Real.pi / ω)
  let c := (α Z).im / a
  let W := Z - c • H
  have hW : (α W).im = 0 := by
    change (Complex.imLm.comp α) (Z - c • H) = 0
    rw [map_sub, map_smul]
    change (α Z).im - ((α Z).im / a) * a = 0
    rw [div_mul_cancel₀ _ ha.ne', sub_self]
  have hfix : R.adjoint (R.compactCartanRootReflectionRepresentative α X) W = W := by
    have hvel (t : ℝ) : HasDerivAt (fun _ : ℝ => (W : R.lieAlgebra)) ⁅X, (W : R.lieAlgebra)⁆ t := by
      rw [hl W, hW, zero_smul]
      exact hasDerivAt_const t _
    exact R.adjoint_exp_smul_eq_of_hasDerivAt X hvel (Real.pi / ω)
  have hdecomp : (Z : R.lieAlgebra) = (W : R.lieAlgebra) + c • (H : R.lieAlgebra) :=
    (sub_add_cancel _ _).symm
  calc
    R.adjoint (R.compactCartanRootReflectionRepresentative α X) Z =
        (W : R.lieAlgebra) + c • (- (H : R.lieAlgebra)) := by
      rw [hdecomp, map_add, map_smul, hfix, hneg]
    _ = (R.rootReflection h α Z : R.lieAlgebra) := by
      rw [R.rootReflection_apply]
      change (↑Z - c • (H : R.lieAlgebra)) + c • (- (H : R.lieAlgebra)) =
        ↑Z - (2 / a * (α Z).im) • (H : R.lieAlgebra)
      rw [smul_neg, ← sub_eq_add_neg, sub_sub, ← add_smul]
      congr 2
      dsimp only [c]
      ring

/-- The exponential representative of the compact root reflection normalizes the Cartan subgroup. -/
theorem compactCartanRootReflectionRepresentative_mem_normalizer (hI : R.IsInnerType)
    (hh : R.IsThetaStableCartan h) {α : h →ₗ[ℝ] ℂ} (hα : R.IsImaginaryCartanRoot h α)
    {X Y : R.lieAlgebra} (hXY : R.IsCompactCartanRootPlane α X Y) :
    (⟨R.compactCartanRootReflectionRepresentative α X,
      R.compactCartanRootReflectionRepresentative_mem_zeroGroup α hXY.1⟩ : R.zeroGroup) ∈
        Subgroup.normalizer (R.cartanSubgroup h : Set R.zeroGroup) := by
  let n : R.zeroGroup := ⟨R.compactCartanRootReflectionRepresentative α X,
    R.compactCartanRootReflectionRepresentative_mem_zeroGroup α hXY.1⟩
  change n ∈ _
  apply (R.mem_cartanNormalizer_iff hI hh.1
    (fun _ hZ _ hW => R.commute_of_mem_thetaStableCartan hh hZ hW) n).mpr
  apply LieSubalgebra.toSubmodule_injective
  apply Submodule.eq_of_le_of_finrank_le
  · rintro _ ⟨Z, hZ, rfl⟩
    change R.adjoint (n : G) Z ∈ h
    rw [show (n : G) = R.compactCartanRootReflectionRepresentative α X from rfl,
      R.adjoint_compactCartanRootReflectionRepresentative hh.1 hα hXY ⟨Z, hZ⟩]
    exact (R.rootReflection h α ⟨Z, hZ⟩).property
  · exact (h.equivMapOfInjective _ (R.adjointLie (n : G)).injective).toLinearEquiv.finrank_eq.le

end Langlands.RealReductive.RealReductiveGroup

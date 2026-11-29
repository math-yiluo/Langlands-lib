import Langlands.Global.AdelicNormOneSiegelDominatedIntegrability
import Langlands.Global.AdelicNormOneDirectionalPairing
import Mathlib.Topology.Semicontinuity.Basic

/-! # Pairing and dominated convergence on the norm-one rational quotient -/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set Filter
open scoped CategoryTheory.MonObj ENNReal NNReal Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Global.AdelicGroupPoints

open GroupScheme AdelicSiegelFactors Automorphic.GroupSchemeFunctions

variable {F : Type} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

local notation "A" => AdelicGroupPoints F G
local notation "S" => FinitePlotSmoothRationalFunctions F G
local notation "Q" => NormOneRationalQuotient F G
local notation "nu" => normOneRationalQuotientHaarMeasure F G
local notation "slice" => normOnePairingSlice (1 : A)

omit [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom] in
/-- The norm-one slice is continuous as a function on the quotient. -/
theorem continuous_normOnePairingSlice (a : A) (f : S) : Continuous (normOnePairingSlice a f) := by
  rw [LeftCosetSpace.continuous_iff (rationalNormOneSubgroup F G)]
  change Continuous (fun y : normOneSubgroup F G => evaluate F G f.val (y.val * a))
  exact f.val.property.comp (continuous_subtype_val.mul continuous_const)

/-- Rapid logarithmic bounds on the product of a family and a test give an integrable
majorant for their norm-one pairings on every compact parameter set. Continuity of the
family at each adelic point then gives continuity of the pairing. -/
def NormOneSiegelPairingStatement : Prop :=
  IsConnectedReductive G → ∀ {N : ℕ} (rho : MatrixRepresentation G (Fin N)), IsClosedSubgroup rho →
  ∀ {X : Type} [MetricSpace X] [ProperSpace X] (f : X → S) (g : S),
    (∀ y, Continuous (fun u => evaluate F G (f u).val y)) →
    (∀ (C₀ : Set X), IsCompact C₀ →
      ∀ (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G)
        (v : cocharacterLattice T) (T₀ : CommGroupScheme (Spec (CommRingCat.of F)))
        (j : T₀ ⟶ T), IsSiegelAlgebraicSetup F G T i v T₀ j →
      ∀ (C : CompactFactors F G (Standard.unipotentScheme i v ∅) (Standard.leviScheme i v ∅))
        (t : ℝ≥0ˣ) (Ω : Set A), IsCompact Ω → ∀ d : ℕ,
      ∃ B : ℝ, 0 ≤ B ∧ ∀ u ∈ C₀, ∀ a y,
        IsSiegelPoint F G T i v T₀ j C t Ω a y → y ∈ normOneSubgroup F G →
        ‖evaluate F G (f u).val y * star (evaluate F G g.val y)‖ ≤
          B * (siegelModulus F G T i v T₀ j a / adelicLogHeight F G rho y ^ d)) →
    (∀ u, Integrable (fun q => slice (f u) q * star (slice g q)) nu) ∧
    Continuous (fun u => ∫ q, slice (f u) q * star (slice g q) ∂nu)

set_option maxHeartbeats 2200000 in
/-- Construct a common integrable majorant by the lower semicontinuous supremum of the
absolute values of the paired integrands. -/
theorem normOneSiegelPairing : NormOneSiegelPairingStatement (F := F) (G := G) := by
  intro hG N rho hrho X _ _ f g hf hBound
  obtain ⟨T, i, v, T₀, j, hSetup, C, t, Ω, d, hΩ, hInt⟩ := normOneSiegelDecayIntegrability F G hG rho hrho
  let H (u : X) (y : A) := evaluate F G (f u).val y * star (evaluate F G g.val y)
  let I (u : X) (q : Q) := slice (f u) q * star (slice g q)
  have hOut (u : X) (q : Q) : I u q = H u (q.out : normOneSubgroup F G).val := by
    have hq : LeftCosetSpace.mk (rationalNormOneSubgroup F G) q.out = q := Quotient.out_eq q
    conv_lhs => rw [← hq]
    dsimp only [I, H]
    rw [normOnePairingSlice_mk, normOnePairingSlice_mk, mul_one]
  have hI (u : X) : Continuous (I u) := (continuous_normOnePairingSlice 1 (f u)).mul
    (Complex.continuous_conj.comp (continuous_normOnePairingSlice 1 g))
  have hMajor (C₀ : Set X) (hC₀ : IsCompact C₀) : ∃ p : Q → ℝ, Integrable p nu ∧
      ∀ u ∈ C₀, ∀ᵐ q ∂nu, ‖I u q‖ ≤ p q := by
    obtain ⟨B, hB, hBnd⟩ := hBound C₀ hC₀ T i v T₀ j hSetup C t Ω hΩ d
    let b := B + 1
    have hb : 0 < b := by dsimp only [b]; positivity
    let Hsup (y : A) := ⨆ u : C₀, ENNReal.ofReal (‖H u.val y‖ / b)
    let Isup (q : Q) := ⨆ u : C₀, ENNReal.ofReal (‖I u.val q‖ / b)
    have hHsup : Measurable Hsup := by
      have hC (u : C₀) : Continuous (fun y => ENNReal.ofReal (‖H u.val y‖ / b)) :=
        ENNReal.continuous_ofReal.comp
          (((f u.val).val.property.mul (Complex.continuous_conj.comp g.val.property)).norm.div_const b)
      exact (lowerSemicontinuous_iSup fun u => (hC u).lowerSemicontinuous).measurable
    have hIsup : Measurable Isup := by
      exact (lowerSemicontinuous_iSup fun u : C₀ =>
        (ENNReal.continuous_ofReal.comp ((hI u.val).norm.div_const b)).lowerSemicontinuous).measurable
    have hInv : ∀ r ∈ rationalSubgroup F G, ∀ y, Hsup (r * y) = Hsup y := by
      rintro _ ⟨r, rfl⟩ y
      simp only [Hsup, H, evaluate_rational_mul]
    have hDom : ∀ a y, IsSiegelPoint F G T i v T₀ j C t Ω a y → y ∈ normOneSubgroup F G →
        Hsup y ≤ ENNReal.ofReal (siegelModulus F G T i v T₀ j a / adelicLogHeight F G rho y ^ d) := by
      intro a y hSiegel hyOne
      apply iSup_le
      intro u
      apply ENNReal.ofReal_le_ofReal
      apply (div_le_iff₀ hb).mpr
      have hNonneg : 0 ≤ siegelModulus F G T i v T₀ j a / adelicLogHeight F G rho y ^ d := by
        apply div_nonneg
        · unfold siegelModulus
          exact finprod_nonneg fun _ => finprod_nonneg fun _ => pow_nonneg (NNReal.coe_nonneg _) _
        · exact pow_nonneg (zero_le_one.trans (one_le_adelicLogHeight rho y)) _
      exact (hBnd u.val u.property a y hSiegel hyOne).trans (by
        rw [mul_comm B]
        exact mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) hNonneg)
    have hInt' : (∫⁻ q, Isup q ∂nu) ≠ ∞ := by
      have hEq (q : Q) : Isup q = Hsup (q.out : normOneSubgroup F G).val := by
        simp only [Isup, Hsup, hOut]
      simp_rw [hEq]
      exact (hInt Hsup hHsup hInv hDom).ne
    refine ⟨fun q => b * (Isup q).toReal,
      (integrable_toReal_of_lintegral_ne_top hIsup.aemeasurable hInt').const_mul b, ?_⟩
    intro u hu
    filter_upwards [ae_lt_top hIsup hInt'] with q hq
    have hLe : ENNReal.ofReal (‖I u q‖ / b) ≤ Isup q :=
      le_iSup (fun k : C₀ => ENNReal.ofReal (‖I k.val q‖ / b)) ⟨u, hu⟩
    have hReal := ENNReal.toReal_mono hq.ne hLe
    rw [ENNReal.toReal_ofReal (div_nonneg (norm_nonneg _) hb.le)] at hReal
    rw [mul_comm b]
    exact (div_le_iff₀ hb).mp hReal
  have hIntegrable (u : X) : Integrable (I u) nu := by
    obtain ⟨p, hp, hLe⟩ := hMajor {u} isCompact_singleton
    exact hp.mono' (hI u).aestronglyMeasurable (hLe u (mem_singleton u))
  refine ⟨hIntegrable, continuous_iff_continuousAt.mpr fun u => ?_⟩
  obtain ⟨p, hp, hLe⟩ := hMajor (Metric.closedBall u 1) (isCompact_closedBall u 1)
  have hBall : ∀ᶠ k in 𝓝 u, k ∈ Metric.closedBall u 1 := Metric.closedBall_mem_nhds u zero_lt_one
  apply continuousAt_of_dominated (Eventually.of_forall fun u => (hI u).aestronglyMeasurable)
    (hBall.mono fun k hk => hLe k hk) hp
  exact ae_of_all _ fun q => by
    simp_rw [hOut]
    exact ((hf (q.out : normOneSubgroup F G).val).mul continuous_const).continuousAt

end Langlands.Global.AdelicGroupPoints

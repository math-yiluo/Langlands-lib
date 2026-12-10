import Langlands.Covering.KazhdanPatterson.KPCoveredLocalIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPRealPlaceSimpleNormalization

/-! # The real rank-one integral with an exact inverse Weyl lift -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.GeneralLinear Langlands.GeneralLinear.PositiveSpherical
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

universe v w

variable {m : ℕ} {i j : Fin (m + 1)}
  {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (hij : i.val + 1 = j.val) (ι : W →* E)

/-- The exact inverse simple Weyl lift gives the real cotangent integral at the right argument
translated by its quotient with the quarter-turn lift. -/
def KPRealQuarterTurnIntertwiningStatement : Prop :=
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  ∀ (k b : W), q k = blockRotation (m + 1) i (Real.pi / 2) →
    q b = (permutation (m + 1) ℝ (simpleReflection i j))⁻¹ →
    ∀ (f : E → ℂ) (g : E),
      kpCoveredLocalIntertwiningIntegral volume l ι (simpleReflection i j) b f g =
        ∫ t : ℝ, f (ι k * ι (l (kpRealSimpleRoot hij t)) * (ι (k⁻¹ * b) * g))

theorem kpRealQuarterTurnIntertwining :
    KPRealQuarterTurnIntertwiningStatement hn hq hc hk hij ι := by
  intro k b hkp hbp f g
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  let d := k⁻¹ * b
  let ε : Fin (m + 1) → ℝˣ := fun a => if a = j then -1 else 1
  let x := kpRealSimpleRoot hij
  have hne := ne_of_succ hij
  have hb : q d = (Iwasawa.diagonalUnits ε)⁻¹ := by
    have hperm :
        (permutation (m + 1) ℝ (simpleReflection i j))⁻¹ =
          permutation (m + 1) ℝ (Equiv.swap i j) := by
      simp [simpleReflection]
    rw [show d = k⁻¹ * b from rfl, map_mul, map_inv, hkp, hbp, hperm,
      blockRotation_quarterTurn hij.symm, mul_inv_rev, mul_assoc, inv_mul_cancel, mul_one]
  have hscale (t : ℝ) : d * l (x t) * d⁻¹ = l (x (-t)) := by
    have hmat : q d * (x t).val * (q d)⁻¹ = (x (-t)).val := by
      rw [hb, inv_inv]
      change (Iwasawa.diagonalUnits ε)⁻¹ *
          PositiveSpherical.transvectionUnit i j hne t * Iwasawa.diagonalUnits ε =
        PositiveSpherical.transvectionUnit i j hne (-t)
      rw [mul_assoc, transvectionUnit_mul_diagonalUnits, inv_mul_cancel_left]
      simp [ε, hne]
    have hmem : q d * (x t).val * (q d)⁻¹ ∈ upperUnipotent (m + 1) ℝ := by
      rw [hmat]
      exact (x (-t)).property
    have heq : (⟨q d * (x t).val * (q d)⁻¹, hmem⟩ : upperUnipotent (m + 1) ℝ) = x (-t) :=
      Subtype.ext hmat
    have h := conj_glUpperUnipotentSplitting hn hq hc hk d (x t) hmem
    change d * l (x t) * d⁻¹ = l ⟨_, hmem⟩ at h
    rwa [heq] at h
  let G (t : ℝ) := f (ι k * ι (l (x t)) * (ι d * g))
  let J (t : ℝ) := f (ι (b * l (x t)) * g)
  have hJ (t : ℝ) : J t = G (-t) := by
    have hmove : b * l (x t) = k * l (x (-t)) * d := by
      rw [← hscale, show b = k * d by rw [show d = k⁻¹ * b from rfl, mul_inv_cancel_left]]
      group
    dsimp only [J, G]
    rw [hmove]
    simp only [map_mul, mul_assoc]
  let e := @MeasurableEquiv.funUnique _ ℝ (PositiveSpherical.simpleRootUnique hij) _
  have hμ : MeasurePreserving e
      (Measure.pi fun _ : InversionRoot (simpleReflection i j) => (volume : Measure ℝ)) volume := by
    let _ := PositiveSpherical.simpleRootUnique hij
    convert measurePreserving_funUnique (volume : Measure ℝ) (InversionRoot (simpleReflection i j))
  change kpCoveredLocalIntertwiningIntegral volume l ι (simpleReflection i j) b f g = ∫ t, G t
  calc
    _ = ∫ y, J (e y)
          ∂(Measure.pi fun _ : InversionRoot (simpleReflection i j) => volume) := by
      unfold kpCoveredLocalIntertwiningIntegral
      apply integral_congr_ae
      filter_upwards with y
      have hy :
          (⟨((inversionCoordinates (F := ℝ) (simpleReflection i j)).symm y).val,
            inversionUnipotent_le_upperUnipotent _ ((inversionCoordinates (F := ℝ)
              (simpleReflection i j)).symm y).property⟩ : upperUnipotent (m + 1) ℝ) =
            x (y (PositiveSpherical.simpleRootUnique hij).default) := by
        apply Subtype.ext
        exact inversionCoordinates_symm_simpleReflection hij y
      exact congrArg (fun a => f (ι (b * l a) * g)) hy
    _ = ∫ t, J t := hμ.integral_comp' J
    _ = ∫ t, G (-t) := integral_congr_ae (Filter.Eventually.of_forall hJ)
    _ = _ := by
      simpa only [neg_one_mul, inv_neg, inv_one, abs_neg, abs_one, one_smul] using
        Measure.integral_comp_mul_left G (-1)

end Langlands.KazhdanPatterson

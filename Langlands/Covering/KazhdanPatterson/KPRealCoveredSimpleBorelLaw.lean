import Langlands.Covering.KazhdanPatterson.KPCoveredLocalIntertwiningComposition
import Langlands.Covering.KazhdanPatterson.KPRealSimpleBorelCovariance

/-! # The real Borel law for a covered simple intertwining integral -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.GeneralLinear Langlands.GeneralLinear.PositiveSpherical
open Langlands.NormalizedIntertwining.Archimedean.PositiveIntertwining
open scoped Classical

universe v w

/-- In the covered integral for an adjacent transposition the inversion-coordinate measure
is the supplied measure in the one root coordinate. -/
theorem kpCoveredLocalIntertwiningIntegral_simpleReflection
    {F : Type} [RCLike F] [MeasurableSpace F] [BorelSpace F]
    {m : ℕ} {i j : Fin (m + 1)} (hij : i.val + 1 = j.val) (μ : Measure F)
    {W : Type v} [Group W] {E : Type w} [Group E]
    (l : upperUnipotent (m + 1) F →* W) (ι : W →* E)
    (b : W) (f : E → ℂ) (g : E) :
    kpCoveredLocalIntertwiningIntegral μ l ι (simpleReflection i j) b f g =
      ∫ t : F, f (ι (b * l ⟨PositiveSpherical.transvectionUnit i j (ne_of_succ hij) t,
        transvectionUnit_mem_upperUnipotent (lt_of_succ hij) t⟩) * g) ∂μ := by
  let e := @MeasurableEquiv.funUnique _ F (PositiveSpherical.simpleRootUnique hij) _
  have he : MeasurePreserving e
      (Measure.pi fun _ : InversionRoot (simpleReflection i j) => μ) μ := by
    let _ := PositiveSpherical.simpleRootUnique hij
    convert measurePreserving_funUnique μ (InversionRoot (simpleReflection i j))
  rw [kpCoveredLocalIntertwiningIntegral, ← he.integral_comp']
  apply integral_congr_ae
  filter_upwards with y
  exact congrArg (fun a : upperUnipotent (m + 1) F => f (ι (b * l a) * g))
    (Subtype.ext (inversionCoordinates_symm_simpleReflection hij y))

variable {m : ℕ} {i j : Fin (m + 1)}
  {W : Type v} [Group W] {E : Type w} [Group E]
  {q : W →* GeneralLinear (m + 1) ℝ} {n : ℕ}
  (hn : (n : ℝ) ≠ 0) (hq : Function.Surjective q) (hc : q.ker ≤ Subgroup.center W)
  (hk : ∀ z ∈ q.ker, z ^ n = 1) (ι : W →* E)

/-- The real simple integral for an exact inverse Weyl lift preserves upper-unipotent
invariance and transports diagonal eigenvalues by conjugation and the root Jacobian. -/
def KPRealCoveredSimpleBorelLawStatement : Prop :=
  i.val + 1 = j.val →
  let l := (glUpperUnipotentSplitting n hn q hq hc hk).default.val
  ∀ (b : W), q b = (permutation (m + 1) ℝ (simpleReflection i j))⁻¹ →
    ∀ (f : E → ℂ), (∀ u g, f (ι (l u) * g) = f g) →
    let G := kpCoveredLocalIntertwiningIntegral volume l ι (simpleReflection i j) b f
    (∀ u g, G (ι (l u) * g) = G g) ∧
      ∀ (a : Fin (m + 1) → ℝˣ) (d : W), q d = Iwasawa.diagonalUnits a →
        ∀ B : ℂ, (∀ g, f (ι (b * d * b⁻¹) * g) = B * f g) →
          ∀ g, G (ι d * g) =
            B * ((|(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ : ℝ) : ℂ) * G g

theorem kpRealCoveredSimpleBorelLaw :
    KPRealCoveredSimpleBorelLawStatement hn hq hc hk ι (i := i) (j := j) := by
  intro hij l b hb f hU
  let G := kpCoveredLocalIntertwiningIntegral volume l ι (simpleReflection i j) b f
  have hG (g : E) : G g = ∫ t : ℝ, f (ι (b * l (kpRealSimpleRoot hij t)) * g) := by
    exact kpCoveredLocalIntertwiningIntegral_simpleReflection hij volume l ι b f g
  have hmono : q b = permutation (m + 1) ℝ (Equiv.swap i j) * Iwasawa.diagonalUnits 1 := by
    simpa [simpleReflection] using hb
  have hcov (a : Fin (m + 1) → ℝˣ) (d : W) (hd : q d = Iwasawa.diagonalUnits a)
      (B : ℂ) (hB : ∀ g, f (ι (b * d * b⁻¹) * g) = B * f g)
      (u : upperUnipotent (m + 1) ℝ) (g : E) :
      G (ι (d * l u) * g) = B * ((|(a i : ℝ)⁻¹ * (a j : ℝ)|⁻¹ : ℝ) : ℂ) * G g := by
    simp only [hG]
    exact kpRealSimpleBorelCovariance hn hq hc hk hij ι 1 a b d hmono hd f hU B hB u g
  refine ⟨?_, ?_⟩
  · intro u g
    have hB (y : E) : f (ι (b * 1 * b⁻¹) * y) = (1 : ℂ) * f y := by simp
    simpa only [one_mul, map_one, Pi.one_apply, Units.val_one, inv_one, mul_one, abs_one,
      Complex.ofReal_one] using hcov 1 1 (by simp) 1 hB u g
  · intro a d hd B hB g
    simpa only [map_one, mul_one] using hcov a d hd B hB 1 g

end Langlands.KazhdanPatterson

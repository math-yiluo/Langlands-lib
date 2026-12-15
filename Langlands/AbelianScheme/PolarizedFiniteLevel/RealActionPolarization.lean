import Langlands.AbelianScheme.PolarizedFiniteLevel.MixedPolarizationDegree
import Langlands.AbelianScheme.RationalTateBimoduleFrame
import Langlands.Global.RealTracePositivity

/-! # Total positivity of a real multiplication factor between polarizations -/

noncomputable section
open CategoryTheory AlgebraicGeometry NumberField

namespace Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness
open Tate.PrimeAdic (rationalEndAction Rational)
open Langlands.AlgebraicGeometry.Picard

set_option maxHeartbeats 1300000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u
variable (P : Prerequisites.{u}) {F : Type*} [Field F] [NumberField F]
    {k : Type u} [Field k] {A B : AbelianScheme (Spec (.of k))}
    (W : DualWitness A) (V : DualWitness B) (ρ : F →+* End0 A)
    (μ : Hom0 A (W.dual P))

/-- The restriction of mixed degree to forms obtained by precomposing with a field action. -/
def actionDegree {d : ℕ} (hg : A.HasRelativeDimension (d + 1)) (L : LineBundle A.X.left) :
    F →ₗ[ℚ] ℚ :=
  let t := (CategoryTheory.End.linearEquiv (R := ℚ) (X := Rationalization.of A)).toLinearMap.comp
    ρ.toRatAlgHom.toLinearMap
  (W.mixedDegree P L hg).comp (((comp0 _ _ _).flip μ).comp t)

omit [NumberField F] in
private theorem sq_pullback (hadj : ∀ x, comp0 _ _ _ (ρ x).asHom μ =
    comp0 _ _ _ μ (W.rationalMap P W (ρ x).asHom)) (c x : F) :
    comp0 _ _ _ (ρ (c * x ^ 2)).asHom μ =
      W.rationalPullback P W (ρ x).asHom (comp0 _ _ _ (ρ c).asHom μ) := by
  rw [sq, ← mul_assoc, mul_comm c x, map_mul, map_mul]
  change comp0 _ _ _ (comp0 _ _ _ (ρ x).asHom
    (comp0 _ _ _ (ρ c).asHom (ρ x).asHom)) μ = _
  simp only [rationalPullback, comp0_assoc, hadj x]

variable [IsAlgClosed k] [IsTotallyReal F]

/-- A nonzero real multiplication factor taking a rational polarization to
a pullback of a rational polarization is totally positive. -/
theorem positive_of_polarization_factor (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : (ℓ : k) ≠ 0)
    {g : ℕ} (hg : A.HasRelativeDimension g) (hg' : 0 < g)
    (hμ : W.IsRationalPolarization P μ)
    (hadj : ∀ x, comp0 _ _ _ (ρ x).asHom μ = comp0 _ _ _ μ (W.rationalMap P W (ρ x).asHom))
    (lam : Hom0 B (V.dual P)) (hlam : V.IsRationalPolarization P lam)
    (f : Hom0 A B) (c : F) (hc : c ≠ 0)
    (he : W.rationalPullback P V f lam = comp0 _ _ _ (ρ c).asHom μ)
    (τ : F →+* ℝ) : 0 < τ c := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hg'.ne'
  obtain ⟨_, hr⟩ := RationalTateBimoduleFrame.rank A ℓ hg hℓ
  let pt := Over.mk (𝟙 (Spec (.of k)))
  let : Nontrivial (Rational A pt ℓ) := Module.nontrivial_of_finrank_pos
    (show 0 < Module.finrank ℚ_[ℓ] (Rational A pt ℓ) by rw [hr]; omega)
  let : Nontrivial (End0 A) := (rationalEndAction pt ℓ A).toRingHom.domain_nontrivial
  obtain ⟨_, ν, _, hν, _⟩ := id hμ
  let L := poincareDiagonalBundle A W.hasDual (groupHom ν).hom.hom
  have hL : L.IsAmple := W.diagonal_ample P ν hν
  apply Global.TotallyReal.positive_of_sq_test (W.actionDegree P ρ μ hg L) c hc _ _ τ
  · intro x hx
    change 0 < W.mixedDegree P L hg (comp0 _ _ _ (ρ (x ^ 2)).asHom μ)
    have hs := W.sq_pullback P ρ μ hadj 1 x
    rw [one_mul, map_one, show (1 : End0 A).asHom = id0 A from rfl, id0_comp0] at hs
    rw [hs]
    refine W.mixedDegree_pullback_pos P W L hg hL _ ?_ _ hμ
    intro hz
    exact hx (ρ.injective (by rw [map_zero]; exact CategoryTheory.End.ext hz))
  · intro x _
    change 0 ≤ W.mixedDegree P L hg (comp0 _ _ _ (ρ (c * x ^ 2)).asHom μ)
    rw [sq_pullback P W ρ μ hadj, ← he, ← rationalPullback_comp P W W V]
    by_cases h : comp0 A A B (ρ x).asHom f = 0
    · simp only [h, rationalPullback, map_zero, LinearMap.zero_apply, le_refl]
    exact (W.mixedDegree_pullback_pos P V L hg hL _ h _ hlam).le

end Langlands.AbelianScheme.PolarizedFiniteLevel.DualWitness

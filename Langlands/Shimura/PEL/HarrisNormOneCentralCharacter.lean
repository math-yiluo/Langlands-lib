import Langlands.Representation.Archimedean.UnitaryCommutant
import Langlands.Shimura.PEL.HarrisKottwitzRealTests

/-!
# Central characters of Harris actions unitary on the norm-one group

An irreducible action with a character on the positive scalars restricts
irreducibly to the norm-one group. Unitarity there gives a character of the
full centre by Schur's lemma.
-/

open Langlands.Archimedean
open scoped InnerProductSpace

namespace Langlands.Shimura.KottwitzReal

universe w h

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)
  {V : Type h} [NormedAddCommGroup V] [InnerProductSpace ℂ V] [CompleteSpace V]
  (π : σ.Points ℝ →* (V →L[ℂ] V))

/-- A central character on the positive scalars extends to the character of the
full centre acting on the given irreducible Hilbert space. -/
private theorem exists_centralCharacter_of_unitaryOnNormOne
    (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ (g : normOne σ) (x y : V), ⟪π g.val x, π g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : V), π (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    ∃ ξ : Subgroup.center (σ.Points ℝ) →* ℂˣ,
      HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π) ξ ∧
      ∀ r : positiveRealScalars, ξ (scalarCentral σ r.val) = ψ r := by
  have : Nontrivial V := hirr.1
  obtain ⟨v, hv⟩ := exists_ne (0 : V)
  let π₁ := π.comp (normOne σ).subtype
  have hirr₁ : IsTopologicallyIrreducible π₁ := by
    refine ⟨hirr.1, fun U hU hstable => hirr.2 U hU ?_⟩
    intro g x hx
    let r : positiveRealScalars := ⟨scale σ g, scale_mem_positiveRealScalars σ g⟩
    rw [← scalarPoint_mul_normalized σ g, map_mul]
    change π (scalarPoint σ r.val) (π₁ (normalized σ g) x) ∈ U
    rw [hψ r]
    exact U.smul_mem _ (hstable (normalized σ g) x hx)
  have hc (z : Subgroup.center (σ.Points ℝ)) :
      ∃ c : ℂ, π z.val = c • ContinuousLinearMap.id ℂ V := by
    apply exists_eq_scalar_of_unitary_commute π₁ hunit hirr₁
    intro g
    change π z.val * π g.val = π g.val * π z.val
    rw [← map_mul, ← map_mul, (Subgroup.mem_center_iff.mp z.property g.val).symm]
  choose c hc using hc
  have hscalar (z : Subgroup.center (σ.Points ℝ)) (x : V) :
      π z.val x = c z • x := by
    simpa only [smul_apply, ContinuousLinearMap.id_apply] using
      congrArg (fun T : V →L[ℂ] V => T x) (hc z)
  have hnonzero (z : Subgroup.center (σ.Points ℝ)) : c z ≠ 0 := by
    intro hz
    apply hv
    calc
      v = π (z.val⁻¹ * z.val) v := by rw [inv_mul_cancel, map_one]; rfl
      _ = π z.val⁻¹ (π z.val v) := by rw [map_mul]; rfl
      _ = 0 := by rw [hscalar, hz, zero_smul, map_zero]
  let ξ : Subgroup.center (σ.Points ℝ) →* ℂˣ :=
    { toFun := fun z => Units.mk0 (c z) (hnonzero z)
      map_one' := Units.ext (smul_left_injective ℂ hv (by
        change c 1 • v = (1 : ℂ) • v
        rw [← hscalar, Subgroup.coe_one, map_one, one_smul]
        rfl))
      map_mul' a b := Units.ext (smul_left_injective ℂ hv (by
        change c (a * b) • v = (c a * c b) • v
        calc
          _ = π (a * b).val v := (hscalar _ _).symm
          _ = π a.val (π b.val v) := by rw [Subgroup.coe_mul, map_mul]; rfl
          _ = _ := by rw [hscalar a, hscalar b, smul_smul])) }
  refine ⟨ξ, hscalar, fun r => Units.ext (smul_left_injective ℂ hv ?_)⟩
  exact (hscalar (scalarCentral σ r.val) v).symm.trans (hψ r v)

/-- The full central character of an irreducible Hilbert action that is unitary
on the norm-one group and has a positive-scalar character. -/
noncomputable def centralCharacterOfUnitaryOnNormOne
    (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ (g : normOne σ) (x y : V), ⟪π g.val x, π g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : V), π (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    Subgroup.center (σ.Points ℝ) →* ℂˣ :=
  (exists_centralCharacter_of_unitaryOnNormOne σ π hirr hunit hψ).choose

theorem centralCharacterOfUnitaryOnNormOne_spec
    (hirr : IsTopologicallyIrreducible π)
    (hunit : ∀ (g : normOne σ) (x y : V), ⟪π g.val x, π g.val y⟫_ℂ = ⟪x, y⟫_ℂ)
    {ψ : positiveRealScalars →* ℂˣ}
    (hψ : ∀ (r : positiveRealScalars) (x : V), π (scalarPoint σ r.val) x = (ψ r : ℂ) • x) :
    HasCentralCharacter σ (ContinuousLinearMap.toLinearMapRingHom.toMonoidHom.comp π)
      (centralCharacterOfUnitaryOnNormOne σ π hirr hunit hψ) ∧
    ∀ r : positiveRealScalars,
      centralCharacterOfUnitaryOnNormOne σ π hirr hunit hψ (scalarCentral σ r.val) = ψ r :=
  (exists_centralCharacter_of_unitaryOnNormOne σ π hirr hunit hψ).choose_spec

end Langlands.Shimura.KottwitzReal

import Langlands.Analysis.Local.QuotientMeasureEquiv
import Langlands.Representation.Archimedean.UnitaryIndexTwoSplitting
import Langlands.Shimura.PEL.HarrisNormOneCoefficientTransfer

/-! # Matrix coefficients of multiplier-one constituents -/

noncomputable section

open Algebra NumberField MeasureTheory MeasureTheory.Measure Langlands.Archimedean
open scoped ENNReal InnerProductSpace

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.KottwitzReal

universe u v w h

variable {A : Type w} [Ring A] [Algebra ℚ A] (σ : AlgebraInvolution ℚ A)

theorem normOneUnitary_eq_top_or_index_eq_two :
    normOneUnitary σ = ⊤ ∨ (normOneUnitary σ).index = 2 := by
  by_cases ht : normOneUnitary σ = ⊤
  · exact Or.inl ht
  right
  obtain ⟨r, hr⟩ := not_forall.mp (mt (Subgroup.eq_top_iff' (normOneUnitary σ)).mpr ht)
  have hr' : (normOneMultiplier σ r : ℝ) = -1 :=
    (normOneMultiplier_eq_one_or_neg_one σ r).resolve_left (fun h => hr (Units.val_eq_one.mp h))
  apply (normOneUnitary σ).index_eq_two_iff_exists_notMem_and.mpr
  refine ⟨r, hr, fun g => ?_⟩
  rcases normOneMultiplier_eq_one_or_neg_one σ g with hg | hg
  · exact Or.inr (Units.val_eq_one.mp hg)
  · left
    change normOneMultiplier σ (g * r) = 1
    rw [← Units.val_eq_one, map_mul, Units.val_mul, hg, hr']
    norm_num

private def normOneUnitaryConjugation [Module.Finite ℚ A] (r : normOne σ) :
    normOneUnitary σ ≃ₜ* normOneUnitary σ :=
  Langlands.QuotientIntegration.subgroupContinuousMulEquiv
    { toMulEquiv := MulAut.conj r
      continuous_toFun := (continuous_const.mul continuous_id).mul continuous_const
      continuous_invFun := (continuous_const.mul continuous_id).mul continuous_const }
    (normOneUnitary σ) (normOneUnitary σ) fun g => by
      change normOneMultiplier σ (r * g * r⁻¹) = 1 ↔ normOneMultiplier σ g = 1
      rw [map_mul, map_mul, map_inv, mul_right_comm, mul_inv_cancel, one_mul]

variable {E : Type u} {F : Type v}
  [Field E] [NumberField E] [NumberField.IsTotallyReal E]
  [Field F] [NumberField F] [NumberField.IsTotallyComplex F]
  [Algebra E F] [IsQuadraticExtension E F]
  [Algebra E A] [Algebra F A] [IsScalarTower E F A] [IsScalarTower ℚ E A]
  {n : ℕ} {D : CentralSimpleUnitaryData E F A n}
  {Φ : (E →+* ℝ) → (F →+* ℂ)} {C : HarrisSignatureCharts D.toSecondKindInvolution n Φ}

local notation "σ₀" => D.rationalInvolution
local notation "G" => AlgebraInvolution.Points σ₀ ℝ
local notation "G₁" => ↥(normOne σ₀)
local notation "U" => normOneUnitary σ₀

namespace RealRepresentation

variable (P : RealRepresentation.{u,v,w,h} D C)

/-- The unitary-group restriction of the real representation. -/
abbrev normOneUnitaryAction : U →* (P.Space →L[ℂ] P.Space) :=
  P.normOneAction.comp (U).subtype

/-- For a representation with central character, unitary on the norm-one slice,
`Lᵖ` coefficients for all Hilbert vectors in a nonzero closed invariant subspace
of the multiplier-one restriction and every subgroup Haar measure imply `Lᵖ`
coefficients for the `K_∞`-finite vectors on the full slice. -/
theorem hasLpCoefficients_of_normOneUnitary_submodule
    {χ : Subgroup.center G →* ℂˣ} (hχ : HasCentralCharacter σ₀ P.linearAction χ)
    (hP : P.IsUnitaryOnNormOne) (μ : Measure G₁) [μ.IsHaarMeasure] (p : ℝ≥0∞)
    (V : Submodule ℂ P.Space) (hV : IsClosed (V : Set P.Space)) (hV₀ : V ≠ ⊥)
    (hstable : ∀ g : U, ∀ x ∈ V, P.normOneUnitaryAction g x ∈ V)
    (hcoef : ∀ ν : Measure U, ν.IsHaarMeasure → ∀ x y : V,
      MemLp (fun g : U => ⟪(x : P.Space), P.normOneUnitaryAction g y⟫_ℂ) p ν) :
    P.HasLpCoefficients μ p := by
  let : Module.Finite ℚ A := D.finite_rat
  let ν : Measure U := μ.comap (U).subtype
  have hν : ν.IsHaarMeasure := isHaarMeasure_comap_normOneUnitary σ₀ μ
  have hirr := P.isTopologicallyIrreducible_normOne hχ
  have hπ (g : G₁) (x y : P.Space) :
      ⟪P.normOneAction g x, P.normOneAction g y⟫_ℂ = ⟪x, y⟫_ℂ := hP g x y
  have hvLp (x y : P.Space) (hx : x ∈ V) (hy : y ∈ V) :
      MemLp (fun g : U => ⟪x, P.normOneUnitaryAction g y⟫_ℂ) p ν :=
    hcoef ν hν ⟨x, hx⟩ ⟨y, hy⟩
  suffices hall : ∀ x y : P.Space,
      MemLp (fun g : U => ⟪x, P.normOneUnitaryAction g y⟫_ℂ) p ν by
    intro x y
    exact P.memLp_normOneAction_of_memLp_normOneUnitary hP μ p hall x y
  by_cases hVtop : V = ⊤
  · exact fun x y => hvLp x y (hVtop ▸ Submodule.mem_top) (hVtop ▸ Submodule.mem_top)
  have hidx : (U).index = 2 := by
    rcases normOneUnitary_eq_top_or_index_eq_two σ₀ with ht | hidx
    · have hstable' (g : G₁) (x : P.Space) (hx : x ∈ V) : P.normOneAction g x ∈ V :=
        hstable ⟨g, ht ▸ Subgroup.mem_top g⟩ x hx
      exact False.elim (hVtop ((hirr.2 V hV hstable').resolve_left hV₀))
    · exact hidx
  obtain ⟨r, hr, _⟩ := (U).index_eq_two_iff_exists_notMem_and.mp hidx
  have hsplit : V.map (P.normOneAction r).toLinearMap = Vᗮ :=
    map_eq_orthogonal_of_index_two P.normOneAction U hidx hπ hirr V hV hstable hV₀ hVtop r hr
  let e := normOneUnitaryConjugation σ₀ r⁻¹
  have hν' : (ν.map e).IsHaarMeasure := e.isHaarMeasure_map ν
  have hvLp' (x y : P.Space) (hx : x ∈ Vᗮ) (hy : y ∈ Vᗮ) :
      MemLp (fun g : U => ⟪x, P.normOneUnitaryAction g y⟫_ℂ) p ν := by
    rw [← hsplit] at hx hy
    obtain ⟨a, ha, rfl⟩ := hx
    obtain ⟨b, hb, rfl⟩ := hy
    have hf := (e.toHomeomorph.measurableEmbedding.memLp_map_measure_iff).mp
      (hcoef (ν.map e) hν' ⟨a, ha⟩ ⟨b, hb⟩)
    have he (g : U) : r * (e g : G₁) = (g : G₁) * r := by
      change r * (r⁻¹ * (g : G₁) * (r⁻¹)⁻¹) = (g : G₁) * r
      group
    refine MemLp.ae_eq (Filter.Eventually.of_forall fun g => ?_) hf
    change ⟪a, P.normOneAction (e g) b⟫_ℂ =
      ⟪P.normOneAction r a, P.normOneAction (g : G₁) (P.normOneAction r b)⟫_ℂ
    calc
      _ = ⟪P.normOneAction r a, P.normOneAction r (P.normOneAction (e g) b)⟫_ℂ := (hπ r _ _).symm
      _ = _ := by rw [← mul_apply_eq_comp, ← mul_apply_eq_comp, ← map_mul, ← map_mul, he]
  let : CompleteSpace V := hV.completeSpace_coe
  intro x y
  have hx := V.starProjection_add_starProjection_orthogonal x
  have hy := V.starProjection_add_starProjection_orthogonal y
  refine MemLp.ae_eq (Filter.Eventually.of_forall fun g => ?_)
    ((hvLp _ _ (V.starProjection_apply_mem x) (V.starProjection_apply_mem y)).add
      (hvLp' _ _ (Vᗮ.starProjection_apply_mem x) (Vᗮ.starProjection_apply_mem y)))
  have hstable' (z : P.Space) (hz : z ∈ Vᗮ) : P.normOneUnitaryAction g z ∈ Vᗮ := by
    apply (Submodule.starProjection_apply_eq_zero_iff (K := V)).mp
    rw [starProjection_commutes_of_invariant P.normOneUnitaryAction V hV hstable (fun k => hπ k),
      (Submodule.starProjection_apply_eq_zero_iff (K := V)).mpr hz, map_zero]
  change ⟪V.starProjection x, P.normOneUnitaryAction g (V.starProjection y)⟫_ℂ +
    ⟪Vᗮ.starProjection x, P.normOneUnitaryAction g (Vᗮ.starProjection y)⟫_ℂ =
    ⟪x, P.normOneUnitaryAction g y⟫_ℂ
  conv_rhs => rw [← hx, ← hy]
  rw [map_add, inner_add_left, inner_add_right, inner_add_right,
    Submodule.inner_right_of_mem_orthogonal (V.starProjection_apply_mem x)
      (hstable' _ (Vᗮ.starProjection_apply_mem y)),
    Submodule.inner_left_of_mem_orthogonal (hstable g _ (V.starProjection_apply_mem y))
      (Vᗮ.starProjection_apply_mem x), add_zero, zero_add]

end RealRepresentation

end Langlands.Shimura.KottwitzReal

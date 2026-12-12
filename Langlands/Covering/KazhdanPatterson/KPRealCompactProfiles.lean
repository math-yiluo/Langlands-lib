import Langlands.Covering.GenuineArchimedeanChartLift
import Langlands.Covering.GenuineBorelCompactIntertwining
import Langlands.Covering.GenuineBorelIwasawaHeight
import Langlands.Covering.KazhdanPatterson.KPAdelicRealAngleChart
import Langlands.Covering.KazhdanPatterson.KPArchimedeanPlaceUpperLift
import Langlands.Representation.Archimedean.RealBlockFourierFinite
import Langlands.Representation.Archimedean.RealInductionStagesFamily
import Langlands.Representation.Archimedean.RealStandardModuleFourier

/-! # Finite-dimensional real compact profiles of adelic sections -/

noncomputable section

open NumberField Set TopologicalSpace
open Langlands.Archimedean Langlands.Archimedean.RealBlockRotation
open Langlands.Archimedean.RealBlockFourierFinite
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open scoped Classical ContDiff Manifold Matrix.Norms.Operator

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.KazhdanPatterson

universe u w

variable {K : Type u} [Field K] [NumberField K] {r : ℕ}
  {v : NumberField.InfinitePlace K} (hv : v.IsReal)
  {E : Type w} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* AdelicGL K r)

local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsReal hv
set_option quotPrecheck false
local notation "W" => (Pᵥ).coveredFactor p
local notation "q" => (Pᵥ).coveredFactorProjection p
local notation "ι" => (Pᵥ).coveredFactor p |>.subtype
local notation "C" => (unitaryCompact ℝ r).comap q

set_option maxHeartbeats 1600000 in
/-- Every flat translate at a fixed complementary-place argument has a profile in a
single finite-dimensional space on the covered orthogonal group. Its angular restrictions
are smooth, and are trigonometric polynomials when the factor projection is injective. -/
theorem exists_kpRealCompactProfileSpace (hp : IsCoveringMap p)
    (hsurj : Function.Surjective p) {f : E → ℂ} (hfc : Continuous f)
    (hfs : IsArchimedeanSmooth p f) (hfK : IsInfiniteCompactFinite p f)
    (g₀ : E) (hg₀ : (Pᵥ).component (p g₀) = 1) :
    ∃ (S : Submodule ℂ (C → ℂ)), FiniteDimensional ℂ S ∧
      (∀ ν y, (fun κ : C => flatBorelFamily p f ν (y * ι κ.val * g₀)) ∈ S) ∧
      ∀ (i : ℕ) (_hi : i + 1 < r) (k : ℝ → C), Continuous k →
        (∀ θ, q (k θ).val = blockRotation r i θ) →
        ∀ (d : C) (F : C → ℂ), F ∈ S →
          ContDiff ℝ ∞ (fun θ => F (k θ * d)) ∧
          (Function.Injective q → ∃ D, (fun θ => F (k θ * d)) ∈ trigPoly D) := by
  let C₀ := infiniteCompactPreimage p
  let ρ := (Whittaker.rightTranslation ℂ E).comp C₀.subtype
  let A := FiniteVectors.orbitSpan ρ f
  let : FiniteDimensional ℂ A := hfK
  let B (δ : W) : E := g₀⁻¹ * ι δ * g₀
  have hB (δ : W) : p (B δ) = (Pᵥ).inclusion r (q δ) := by
    change p (g₀⁻¹ * (δ : E) * g₀) = _
    rw [map_mul, map_mul, map_inv, ← (Pᵥ).inclusion_coveredFactorProjection p δ,
      mul_assoc, (Pᵥ).commute_inclusion hg₀ (q δ) |>.eq, inv_mul_cancel_left]
  have hBmem {δ : W} (hδ : q δ ∈ unitaryCompact ℝ r) : B δ ∈ C₀ := by
    change p (B δ) ∈ (standardInfiniteCompact K r).map (AdelicGL.ofInfinite K r).toMonoidHom
    refine ⟨AdelicGL.infinite K r (p (B δ)), ?_, ?_⟩
    · rw [hB]
      exact ((PrimitiveAdelicHeight.mem_standardCompact_iff K r _).mp
        ((Pᵥ).inclusion_mem_standardCompact hδ)).1
    · apply AdelicGL.ext_infinite_finite
      · exact AdelicGL.infinite_ofInfinite K r _
      · change AdelicGL.finite K r (AdelicGL.ofInfinite K r (AdelicGL.infinite K r (p (B δ)))) =
          AdelicGL.finite K r (p (B δ))
        rw [AdelicGL.finite_ofInfinite, hB, (Pᵥ).finite_inclusion]
  let T (κ : C) : A := ⟨ρ ⟨B κ.val, hBmem κ.property⟩ f,
    FiniteVectors.action_mem_orbitSpan ρ ⟨B κ.val, hBmem κ.property⟩ f⟩
  let L : Module.Dual ℂ A →ₗ[ℂ] (C → ℂ) :=
    { toFun := fun ℓ κ => ℓ (T κ)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  refine ⟨LinearMap.range L, inferInstance, ?_, ?_⟩
  · intro ν y
    let e := y * g₀
    let ℓ : Module.Dual ℂ A :=
      borelIwasawaHeightCharacter ν (p e) • (LinearMap.proj e).comp A.subtype
    refine ⟨ℓ, funext fun κ => ?_⟩
    have hstd : p (B κ.val) ∈ PrimitiveAdelicHeight.standardCompact K r := by
      rw [hB]
      exact (Pᵥ).inclusion_mem_standardCompact κ.property
    have heq := congrFun (flatBorelFamily_comp_right_of_mem_standardCompact p ν f hstd) e
    have harg : e * B κ.val = y * ι κ.val * g₀ := by
      dsimp only [e, B]
      group
    change borelIwasawaHeightCharacter ν (p e) * f (e * B κ.val) = _
    rw [← flatBorelFamily_eq_borelIwasawaHeightCharacter p (fun x => f (x * B κ.val)) ν e]
    exact heq.trans (congrArg (flatBorelFamily p f ν) harg)
  · rintro i hi k hkc hkq d _ ⟨ℓ, rfl⟩
    obtain ⟨m, e, c, he⟩ := InductionStages.exists_eval_sum A ℓ
    let b (θ : ℝ) : W := (k θ * d).val
    have hb (θ : ℝ) : q (b θ) = blockRotation r i θ * q d.val := by
      change q ((k θ).val * d.val) = _
      rw [map_mul, hkq]
    have hL : (fun θ => L ℓ (k θ * d)) =
        ∑ j : Fin m, fun θ => c j * f (e j * B (b θ)) := by
      funext θ
      change ℓ (T (k θ * d)) = _
      simp only [he, Finset.sum_apply]
      rfl
    refine ⟨?_, ?_⟩
    · rw [hL, show (∑ j : Fin m, fun θ => c j * f (e j * B (b θ))) =
        (fun θ => ∑ j : Fin m, c j * f (e j * B (b θ))) from
          funext fun _ => Finset.sum_apply ..]
      apply ContDiff.sum
      intro j _
      refine contDiff_const.mul ?_
      let a (θ : ℝ) := (Pᵥ).mixedInclusion r (blockRotation r i θ * q d.val)
      have ha : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ArchimedeanMatrix K r) ∞ a :=
        (Pᵥ).contMDiff_mixedInclusion.comp ((contMDiff_blockRotation r i).mul contMDiff_const)
      have hBc : Continuous (fun θ => B (b θ)) :=
        (continuous_const.mul (continuous_subtype_val.comp
          (continuous_subtype_val.comp (hkc.mul continuous_const)))).mul continuous_const
      have hproj (θ : ℝ) (_ : θ ∈ univ) :
          p (B (b θ)) = AdelicGL.ofInfinite K r ((archimedeanGLCoordinates K r).symm (a θ)) := by
        rw [hB, hb]
        rfl
      exact contDiffOn_univ.mp (hfs.contDiffOn_comp_archimedeanLift isOpen_univ
        ha.contMDiffOn hBc.continuousOn hproj (e j))
    · intro hinj
      let Q := MulEquiv.ofBijective q ⟨hinj, (Pᵥ).coveredFactorProjection_surjective p hsurj⟩
      have hQc : Continuous Q.symm := by
        have hO := ((Pᵥ).isCoveringMap_component_comap hp).isLocalHomeomorph.isOpenMap
        exact Q.toEquiv.continuous_symm_iff.mpr hO
      let s := (ι).comp Q.symm.toMonoidHom
      have hs : Continuous s := continuous_subtype_val.comp hQc
      have hsq (x : GeneralLinear r ℝ) : q (Q.symm x) = x := Q.apply_symm_apply x
      let J (e₀ : E) : (E → ℂ) →ₗ[ℂ] (GeneralLinear r ℝ → ℂ) :=
        { toFun := fun F x => F (e₀ * (g₀⁻¹ * s x * g₀))
          map_add' := fun _ _ => rfl
          map_smul' := fun _ _ => rfl }
      have hK (e₀ : E) : J e₀ f ∈ kFiniteVectors
          (Whittaker.rightTranslation ℂ (GeneralLinear r ℝ)) (unitaryCompact ℝ r) := by
        rw [mem_kFiniteVectors_iff]
        apply Submodule.finiteDimensional_of_le (S₂ := A.map (J e₀))
        apply Submodule.span_le.mpr
        rintro _ ⟨u, rfl⟩
        let u₀ : C₀ := ⟨B (Q.symm u.val), hBmem (by rw [hsq]; exact u.property)⟩
        refine ⟨ρ u₀ f, FiniteVectors.action_mem_orbitSpan ρ u₀ f, ?_⟩
        funext x
        change f ((e₀ * (g₀⁻¹ * s x * g₀)) * (g₀⁻¹ * s u.val * g₀)) =
          f (e₀ * (g₀⁻¹ * s (x * u.val) * g₀))
        rw [map_mul]
        congr 1
        group
      have hpoly (j : Fin m) :
          ∃ D, (fun θ => f (e j * B (b θ))) ∈ trigPoly D := by
        have hc : Continuous (J (e j) f) :=
          hfc.comp (continuous_const.mul ((continuous_const.mul hs).mul continuous_const))
        obtain ⟨D, hD⟩ := exists_trigPoly_of_mem_kFiniteVectors hi hc (hK (e j))
        refine ⟨D, ?_⟩
        have eq : (fun θ => f (e j * B (b θ))) =
            fun θ => J (e j) f (blockRotation r i θ * q d.val) := by
          funext θ
          have h : Q.symm (blockRotation r i θ * q d.val) = b θ := by
            apply hinj
            rw [hsq, hb]
          simp only [J, LinearMap.coe_mk, AddHom.coe_mk, s, MonoidHom.comp_apply,
            MulEquiv.coe_toMonoidHom, h, B]
        rw [eq]
        exact hD (q d.val) d.property
      choose deg hdeg using hpoly
      refine ⟨Finset.univ.sup deg, ?_⟩
      rw [hL]
      apply Submodule.sum_mem
      intro j hj
      exact Submodule.smul_mem _ (c j) (trigPoly_mono (Finset.le_sup hj) (hdeg j))

end Langlands.KazhdanPatterson

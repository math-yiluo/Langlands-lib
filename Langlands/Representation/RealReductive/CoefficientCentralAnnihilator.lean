import Langlands.Representation.RealReductive.CompactTranslateSpherical
import Langlands.Representation.RealReductive.InnerTypeEnvelopingCenterProof
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Central annihilators of translated functions -/

noncomputable section

open scoped ContDiff Manifold TensorProduct
open UniversalEnvelopingAlgebra

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}

section Center

variable {V : Type w} [AddCommGroup V] [Module ℂ V]
  (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V)

private def centralOrbitMap : R.envelopingCenter →ₗ[ℂ] V :=
  (LinearMap.applyₗ (R := ℂ) x).comp
    ((lift ℂ d).toLinearMap.comp R.envelopingCenter.val.toLinearMap)

/-- The ideal in the enveloping centre that annihilates a vector. -/
def centralAnnihilator : Ideal R.envelopingCenter where
  __ := (LinearMap.ker (centralOrbitMap d x)).toAddSubmonoid
  smul_mem' z y hy := by
    change lift ℂ d (y : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x = 0 at hy
    change lift ℂ d ((z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) *
      (y : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra)) x = 0
    rw [map_mul, Module.End.mul_apply, hy, map_zero]

@[simp] theorem mem_centralAnnihilator (z : R.envelopingCenter) :
    z ∈ centralAnnihilator d x ↔
      lift ℂ d (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x = 0 := Iff.rfl

/-- A centre-finite vector has a finite-dimensional quotient by its annihilator. -/
theorem finiteDimensional_quotient_centralAnnihilator
    (hx : IsEnvelopingCenterFinite R d x) :
    FiniteDimensional ℂ (R.envelopingCenter ⧸ centralAnnihilator d x) := by
  let T := centralOrbitMap d x
  have hrange : LinearMap.range T =
      Submodule.span ℂ (Set.range fun z : R.envelopingCenter =>
        lift ℂ d (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x) := by
    rw [← Submodule.span_eq (LinearMap.range T), LinearMap.coe_range]
    rfl
  let : FiniteDimensional ℂ (LinearMap.range T) := by
    rw [hrange]
    exact hx
  have hker : (centralAnnihilator d x).restrictScalars ℂ = LinearMap.ker T := by
    ext z
    rfl
  change FiniteDimensional ℂ (R.envelopingCenter ⧸ (centralAnnihilator d x).restrictScalars ℂ)
  rw [hker]
  exact FiniteDimensional.of_injective T.quotKerEquivRange.toLinearMap
    T.quotKerEquivRange.injective

end Center

section Translate

local instance centralAnnihilatorNormedRing : NormedRing 𝔸 := moduleNormedRing 𝔸
local instance centralAnnihilatorNormedAlgebra : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
local instance centralAnnihilatorExpCharts : ChartedSpace R.lieAlgebra G := R.expChartedSpace

variable {V : Submodule ℂ (G → ℂ)} (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V)
  (a b : G)

private abbrev translatedSpace := V.map (biTranslate a b).toLinearMap

private abbrev translateEquiv : V ≃ₗ[ℂ] translatedSpace (V := V) a b :=
  (biTranslate a b).submoduleMap V

private def translatedLieAction :
    R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (translatedSpace (V := V) a b) :=
  ((translateEquiv (V := V) a b).conjAlgEquiv ℂ).toAlgHom.toLieHom.comp
    (d.comp (R.complexAdjoint b⁻¹).toLieHom)

private theorem lift_translatedLieAction :
    lift ℂ (translatedLieAction d a b) =
      ((translateEquiv (V := V) a b).conjAlgEquiv ℂ).toAlgHom.comp
        ((lift ℂ d).comp (R.envelopingAdjoint b⁻¹).toAlgHom) := by
  apply envelopingAlgHom_ext (K := ℂ) (L := R.complexLieAlgebra)
    (A := Module.End ℂ (translatedSpace (V := V) a b))
  intro X
  simp only [lift_ι_apply, AlgHom.comp_apply, AlgEquiv.coe_toAlgHom, R.envelopingAdjoint_ι]
  rfl

private theorem translatedLieAction_tmul (X : R.lieAlgebra)
    (w : V) (g : G) :
    (translatedLieAction d a b ((1 : ℂ) ⊗ₜ[ℝ] X) (translateEquiv a b w) : G → ℂ) g =
      (d ((1 : ℂ) ⊗ₜ[ℝ] R.adjoint b⁻¹ X) w : G → ℂ) (a * g * b) := by
  simp only [translatedLieAction, LieHom.comp_apply, AlgHom.toLieHom_apply,
    AlgEquiv.coe_toAlgHom, LieEquiv.coe_toLieHom, R.complexAdjoint_tmul,
    LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearEquiv.coe_coe,
    LinearEquiv.symm_apply_apply, translateEquiv, LinearEquiv.submoduleMap_apply, biTranslate_apply]

private theorem translatedLieAction_deriv
    (hd : ∀ (X : R.lieAlgebra) (w : V) (g : G),
      (d ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
        deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0)
    (X : R.lieAlgebra) (w : translatedSpace (V := V) a b) (g : G) :
    (translatedLieAction d a b ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
      deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0 := by
  obtain ⟨w, rfl⟩ := (translateEquiv (V := V) a b).surjective w
  rw [translatedLieAction_tmul, hd]
  congr 1
  funext t
  change (w : G → ℂ) ((a * g * b) * R.exp (t • R.adjoint b⁻¹ X)) =
    (w : G → ℂ) (a * (g * R.exp (t • X)) * b)
  rw [← (R.adjoint b⁻¹).map_smul, R.exp_adjoint_apply]
  simp [← mul_assoc]

/-- All left and right translates of a centre-finite smooth function have a
common finite-codimensional annihilator in the enveloping centre. -/
theorem exists_commonCentralAnnihilator {f : G → ℂ}
    (hR : R.IsInnerType) (hf : IsEnvelopingCenterFiniteFunction R f) :
    ∃ I : Ideal R.envelopingCenter, FiniteDimensional ℂ (R.envelopingCenter ⧸ I) ∧
      ∀ a b : G,
        ∃ (V : Submodule ℂ (G → ℂ)) (d : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V) (x : V),
          (x : G → ℂ) = biTranslate a b f ∧
          (∀ w : V, ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ (w : G → ℂ)) ∧
          (∀ (X : R.lieAlgebra) (w : V) (g : G),
            (d ((1 : ℂ) ⊗ₜ[ℝ] X) w : G → ℂ) g =
              deriv (fun t : ℝ => (w : G → ℂ) (g * R.exp (t • X))) 0) ∧
          centralAnnihilator d x = I := by
  obtain ⟨V, d, x, rfl, hsmooth, hd, hx⟩ := hf
  refine ⟨centralAnnihilator d x, finiteDimensional_quotient_centralAnnihilator d x hx,
    fun a b => ⟨translatedSpace (V := V) a b, translatedLieAction d a b, translateEquiv a b x,
      rfl, ?_, translatedLieAction_deriv d a b hd, ?_⟩⟩
  · intro w
    obtain ⟨w, rfl⟩ := (translateEquiv (V := V) a b).surjective w
    exact contMDiff_biTranslate a b (hsmooth w)
  · ext z
    simp only [mem_centralAnnihilator, lift_translatedLieAction, AlgHom.comp_apply,
      AlgEquiv.coe_toAlgHom]
    rw [innerTypeEnvelopingCenter 𝔸 G R hR b⁻¹ z z.property]
    let e : V ≃ₗ[ℂ] translatedSpace (V := V) a b := translateEquiv a b
    rw [LinearEquiv.conjAlgEquiv_apply, LinearMap.comp_apply, LinearMap.comp_apply,
      LinearEquiv.coe_coe, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
    change e ((lift ℂ d) (z : UniversalEnvelopingAlgebra ℂ R.complexLieAlgebra) x) = 0 ↔ _
    rw [← e.map_zero, e.injective.eq_iff]

end Translate

end Langlands.RealReductive

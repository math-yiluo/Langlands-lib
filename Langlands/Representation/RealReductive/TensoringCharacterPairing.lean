import Langlands.Representation.RealReductive.FullSliceProjectedCharacter
import Langlands.Representation.RealReductive.HarishChandraModuleEquivalence
import Langlands.Representation.RealReductive.TensoringCharacterProjector

/-! # The character pairing of a tensoring image -/

noncomputable section

open Langlands.Analysis Langlands.Archimedean MeasureTheory
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w i

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup 𝔸 G}

namespace RealReductiveGroup

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {Δ : Set ((𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] ℂ)}
  {lam : (𝔱 ⊓ R.realKAlgebra : LieSubalgebra ℝ R.lieAlgebra) →ₗ[ℝ] ℂ}
  {nu : R.lieSplitComponent →ₗ[ℝ] ℂ} {χ : R.envelopingCenter → ℂ}

private theorem IsInfinitesimalCharacterOfParameter.exists_algHom
    (h : R.IsInfinitesimalCharacterOfParameter 𝔱 Δ lam nu χ) :
    ∃ c : R.envelopingCenter →ₐ[ℂ] ℂ, ⇑c = χ := by
  obtain ⟨V, hV, hModule, d, x, hx, _, _, _, hχ⟩ := h.2.2
  let action := (UniversalEnvelopingAlgebra.lift ℂ d).comp R.envelopingCenter.val
  change ∀ z, action z x = χ z • x at hχ
  refine ⟨{
    toFun := χ
    map_zero' := by
      apply smul_left_injective ℂ hx
      change χ 0 • x = (0 : ℂ) • x
      rw [← hχ, map_zero, LinearMap.zero_apply, zero_smul]
    map_one' := by
      apply smul_left_injective ℂ hx
      change χ 1 • x = (1 : ℂ) • x
      rw [← hχ, map_one, Module.End.one_apply, one_smul]
    map_add' := fun a b => by
      apply smul_left_injective ℂ hx
      change χ (a + b) • x = (χ a + χ b) • x
      rw [← hχ, map_add, LinearMap.add_apply, hχ a, hχ b, add_smul]
    map_mul' := fun a b => by
      apply smul_left_injective ℂ hx
      change χ (a * b) • x = (χ a * χ b) • x
      rw [← hχ, map_mul, Module.End.mul_apply, hχ b, map_smul, hχ a, ← mul_smul,
        mul_comm (χ b) (χ a)]
    commutes' := fun c => by
      apply smul_left_injective ℂ hx
      change χ (algebraMap ℂ R.envelopingCenter c) • x = c • x
      rw [← hχ]
      exact LinearMap.congr_fun (AlgHom.commutes action c) x }, rfl⟩

/-- The scalar by which a central element acts on the parameter's nonzero
eigenvector is an algebra character. -/
def IsInfinitesimalCharacterOfParameter.toAlgHom
    (h : R.IsInfinitesimalCharacterOfParameter 𝔱 Δ lam nu χ) :
    R.envelopingCenter →ₐ[ℂ] ℂ :=
  h.exists_algHom.choose

@[simp]
theorem IsInfinitesimalCharacterOfParameter.toAlgHom_apply
    (h : R.IsInfinitesimalCharacterOfParameter 𝔱 Δ lam nu χ) (z : R.envelopingCenter) :
    h.toAlgHom z = χ z :=
  congrFun h.exists_algHom.choose_spec z

end RealReductiveGroup

private local instance : NormedRing 𝔸 := moduleNormedRing 𝔸
private local instance : NormedAlgebra ℝ 𝔸 := moduleNormedAlgebra 𝔸
private local instance : ChartedSpace R.lieAlgebra G := R.expChartedSpace
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) ∞ G := R.lieGroup ∞
private local instance : LieGroup 𝓘(ℝ, R.lieAlgebra) (minSmoothness ℝ 3) G := R.lieGroup _

variable {δ π F : HilbertRepresentation.{v, w} G} [FiniteDimensional ℂ F.Space]

local notation "I" => 𝓘(ℝ, R.lieAlgebra)
local notation "V" => harishChandraSpace R δ.toFrechet
local notation "Z" => R.envelopingCenter

/-- On a connected group with full slice, the tensoring image has the pairing
obtained by applying its central projector to the test for the tensor product. -/
theorem TensoringCharacterProjector.fullSliceCharacter_pairing_eq [ConnectedSpace G]
    {ι : Type i} {ρδ : Representation ℂ R.maximalCompact V}
    {dδ : R.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
    {χ : Z →ₐ[ℂ] ℂ} {ψ : ι → Z →ₐ[ℂ] ℂ}
    (P : TensoringCharacterProjector (R := R) (δ := δ) (π := π) (F := F) ρδ dδ χ ψ)
    (hδ : IsHarishChandraModuleOf R δ.toFrechet ρδ dδ)
    (h₀ : R.zeroGroup = ⊤) (hs : R.lieSplitComponent = ⊥)
    [MeasurableSpace G] [BorelSpace G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
    {μ : Measure R.zeroGroup} [μ.IsHaarMeasure] {χδ χπ : R.splitComponent →* ℂˣ}
    {Θδ Θπ : R.zeroGroup → ℂ} (hΘδ : IsRegularCharacterFunction δ χδ μ Θδ)
    (hΘπ : IsRegularCharacterFunction π χπ μ Θπ) (f : ManifoldTestFunction I G) :
    R.fullSliceCharacterPairing h₀ μ
        (fun g => Θπ g * Matrix.trace (F.finiteDimensionalMatrix (g : G)))
        (leftRegularTestEnvelopingAction I (R.expChartEnvelopingEquiv P.centerElement.val) f) =
      R.fullSliceCharacterPairing h₀ μ Θδ f := by
  have hΘπ' : IsRegularCharacterFunction π χδ μ Θπ := by
    refine ⟨hΘπ.1, fun g hg => hΘπ.2.1 g ?_, fun g hg => hΘπ.2.2 g ?_⟩ <;>
      exact (R.mem_testFunction_of_fullSlice h₀ hs).mpr
        ((R.mem_testFunction_of_fullSlice h₀ hs).mp hg)
  have hTensor := R.isRegularCharacterFunction_tensorFiniteDimensional F h₀ hs hΘπ'
  have hd := hδ.lieAction_eq (isHarishChandraModuleOf_harishChandra R δ.toFrechet)
  refine R.fullSliceCharacter_pairing_eq_of_projector h₀ hs μ R.isInnerType_of_connectedSpace
    δ (F.tensorFiniteDimensional π) P.admissible_image P.admissible_tensor hΘδ hTensor
    P.embedding P.injective ?_ ?_ P.centerElement P.idempotent P.range_eq f
  · intro k x
    rw [← show ρδ k x = harishChandraKAction R δ.toFrechet k x from
      Subtype.ext (hδ.1 k x)]
    exact P.compact_intertwines k x
  · intro X x
    rw [← hd]
    exact P.lie_intertwines X x

end Langlands.RealReductive

import Langlands.Covering.GenuineUnipotentLifts
import Langlands.Covering.KazhdanPatterson.KPComplexPlaceKernelCharacterProof
import Langlands.Covering.KazhdanPatterson.KPLocalUnipotentLifts
import Langlands.Covering.KazhdanPatterson.PowerNeighborhoods
import Langlands.Global.ArchimedeanPlaceModel

/-! # Continuous lift of a complex place to the adelic Kazhdan–Patterson cover -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Langlands.KTheory Langlands.Archimedean Langlands.Global
open Langlands.Covering.GenuineAutomorphic
open scoped Classical Matrix.Norms.Operator

namespace Langlands.KazhdanPatterson

universe u

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n] {r : ℕ}

private theorem kpAdelicGLEval_inl_of_finite_eq_one (v : FinitePlace K) (g : AdelicGL K r)
    (hg : AdelicGL.finite K r g = 1) : kpAdelicGLEval r (.inl v) g = 1 := by
  apply Matrix.GeneralLinearGroup.ext
  intro i j
  change (finitePlaceCompletionRingEquiv v).symm
    ((AdelicGL.finite K r g) i j v) = _
  rw [hg]
  by_cases h : i = j <;> simp [h] <;> rfl

private theorem projection_localEmbedding_at_complex
    {A : Type u} [CommGroup A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    {v : NumberField.InfinitePlace K} (hv : v.IsComplex) (x : Langlands.GeneralLinear r ℂ)
    (y : (D.localCocycle (.inr v)).Extension)
    (hy : y.right = Matrix.GeneralLinearGroup.map
      (ArchimedeanPlaceModel.ofIsComplex hv).ringEquiv.symm.toRingHom x) :
    kpNumberFieldAdelicProjection D (D.localEmbedding (.inr v) y) =
      (ArchimedeanPlaceModel.ofIsComplex hv).inclusion r x := by
  let P := ArchimedeanPlaceModel.ofIsComplex hv
  apply kpAdelicGL_ext
  rintro (w | w)
  · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (by simp)]
    exact (kpAdelicGLEval_inl_of_finite_eq_one w _ (P.finite_inclusion x)).symm
  · by_cases hw : w = v
    · subst w
      rw [kpAdelicGLEval_projection_localEmbedding_self, hy]
      apply Matrix.GeneralLinearGroup.ext
      intro i j
      apply P.ringEquiv.injective
      change P.ringEquiv (P.ringEquiv.symm (x i j)) = P.component (P.inclusion r x) i j
      rw [P.component_inclusion, RingEquiv.apply_symm_apply]
    · rw [kpAdelicGLEval_projection_localEmbedding_of_ne D (fun h => hw (Sum.inr_injective h))]
      exact (P.completionComponent_inclusion_of_ne x hw).symm

variable (hζ : (primitiveRoots n K).Nonempty) (c : ℤ)
  (hc : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K w)))
  (ρ : ∀ w : NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K w)).ker →* rootsOfUnity n K)
  {J : ∀ w : NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K w))}
  (hJ : ∀ w ∈ kpNumberFieldTamePlaces (K := K) n,
    J w = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings w))
  (s : ∀ w : NumberFieldPlace K, J w →* (steinbergPushoutCocycle (hc w) (ρ w)).Extension)
  (hs : ∀ w (x : J w), (s w x).right = x.val)
  {v : NumberField.InfinitePlace K} (hv : v.IsComplex)

local notation "D" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Pᵥ" => ArchimedeanPlaceModel.ofIsComplex hv

variable [TopologicalSpace
  (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).cocycle.Extension]

/-- Insertion at a complex place admits a continuous homomorphic lift through the adelic cover
with the Weil Hilbert pairing when the cover is a topological group and its projection is a
local homeomorphism. -/
def KPComplexPlaceAdelicSplittingStatement : Prop :=
  ∀ [IsTopologicalGroup (D).cocycle.Extension],
    (∀ (α : TypeARoot (r + 1)) (a b : (placeCompletion K (.inr v))ˣ),
      ρ (.inr v) (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inr v) a b)⁻¹) →
    IsLocalHomeomorph p →
    ∃ q : Langlands.GeneralLinear r ℂ →* (D).cocycle.Extension,
      Continuous q ∧ ∀ x, p (q x) = (Pᵥ).inclusion r x

theorem kpComplexPlaceAdelicSplitting :
    KPComplexPlaceAdelicSplittingStatement hζ c hc ρ hJ s hs hv := by
  intro _ hcoeff hp
  let P := (Pᵥ)
  have hρ : ρ (.inr v) = 1 :=
    kpComplexPlaceKernelCharacter K n hζ v r hv (hc (.inr v)) (ρ (.inr v)) _
      (Or.inr rfl) hcoeff
  let q := ((D).localEmbedding (.inr v)).comp
    ((WeilHilbertSymbol.kpComplexPlaceSplitting hζ hv c hc ρ hJ s hs hρ).comp
      (Matrix.GeneralLinearGroup.map P.ringEquiv.symm.toRingHom))
  have hq (x : Langlands.GeneralLinear r ℂ) : p (q x) = P.inclusion r x := by
    apply projection_localEmbedding_at_complex D hv x
    exact WeilHilbertSymbol.kpComplexPlaceSplitting_right hζ hv c hc ρ hJ s hs hρ _
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hP : Continuous (P.inclusion r) :=
    (AdelicGL.ofInfinite K r).continuous.comp
      ((archimedeanGLCoordinates K r).symm.continuous.comp P.contMDiff_mixedInclusion.continuous)
  exact ⟨q, continuous_lift_of_isLocalHomeomorph hp
    (powerMapOpenAtOne_generalLinear r n (Nat.cast_ne_zero.mpr (NeZero.ne n) : (n : ℂ) ≠ 0))
    (kpNumberFieldAdelicProjection_ker_le_center D) (kpNumberFieldAdelicProjection_ker_pow D hA)
    (P.inclusion r) hP q hq, hq⟩

end Langlands.KazhdanPatterson

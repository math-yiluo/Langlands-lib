import Langlands.Representation.Archimedean.WhittakerAutomorphismStatement
import Langlands.Representation.Archimedean.SmoothDerivativeTopology

/-! # Pullback of continuous Whittaker functionals along an intertwining equivalence -/

set_option autoImplicit false
open scoped Manifold ContDiff

namespace Langlands.Archimedean

universe u h g w

namespace WhittakerTransport

variable {𝔤 : Type u} [NormedAddCommGroup 𝔤] [NormedSpace ℝ 𝔤]
  {H : Type h} [TopologicalSpace H] (I : ModelWithCorners ℝ 𝔤 H)
  {G : Type g} [Group G] [TopologicalSpace G] [ChartedSpace H G]
  {E : Type w} [NormedAddCommGroup E] [NormedSpace ℂ E]
  (π : G →* (E →L[ℂ] E)) (θ : MulAut G) (U : E ≃L[ℂ] E)
  (hU : ∀ g v, U (π g v) = π (θ g) (U v))

include hU

omit [TopologicalSpace G] in
private theorem orbit (v : E) :
    orbitMap π (U v) = U.toContinuousLinearMap.restrictScalars ℝ ∘
      (orbitMap π v ∘ (θ.symm : G → G)) := by
  funext g
  change π g (U v) = U (π (θ.symm g) v)
  rw [hU, θ.apply_symm_apply]

private theorem smooth (hθi : ContMDiff I I ∞ (θ.symm : G → G))
    {v : E} (hv : IsSmoothVector I π v) : IsSmoothVector I π (U v) := by
  unfold IsSmoothVector
  rw [orbit π θ U hU v]
  exact (U.toContinuousLinearMap.restrictScalars ℝ).contDiff.contMDiff.comp (hv.comp hθi)

private theorem derivative (hθi : ContMDiff I I ∞ (θ.symm : G → G))
    (X : 𝔤) {v : E} (hv : IsSmoothVector I π v) :
    lieDerivative I π X (U v) =
      U (lieDerivative I π (mfderiv I I (θ.symm : G → G) 1 X) v) := by
  let A := U.toContinuousLinearMap.restrictScalars ℝ
  have hi : MDifferentiableAt I I (θ.symm : G → G) 1 := hθi.mdifferentiableAt (by simp)
  have hf : MDifferentiableAt I 𝓘(ℝ, E) (orbitMap π v) (θ.symm 1) := by
    rw [map_one]
    exact hv.mdifferentiableAt (by simp)
  have hA : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, E) A ((orbitMap π v ∘ θ.symm) 1) :=
    A.differentiableAt.mdifferentiableAt
  unfold lieDerivative
  rw [orbit π θ U hU v, mfderiv_comp 1 hA (hf.comp 1 hi), ContinuousLinearMap.mfderiv_eq,
    mfderiv_comp 1 hf hi, map_one]
  rfl

private theorem word [LieGroup I ∞ G] (hθi : ContMDiff I I ∞ (θ.symm : G → G))
    (Xs : List 𝔤) (v : smoothVectors I π) :
    iteratedLieDerivative I π Xs (U v) =
      U (iteratedLieDerivative I π (Xs.map (mfderiv I I (θ.symm : G → G) 1)) v) := by
  let D : 𝔤 → 𝔤 := mfderiv I I (θ.symm : G → G) 1
  change iteratedLieDerivative I π Xs (U v) = U (iteratedLieDerivative I π (Xs.map D) v)
  induction Xs with
  | nil => rfl
  | cons X Xs ih =>
      rw [List.map_cons, iteratedLieDerivative_cons, ih, iteratedLieDerivative_cons]
      apply derivative I π θ U hU hθi
      rw [← smoothIteratedLieDerivative_apply]
      exact (smoothIteratedLieDerivative I π _ v).property

end WhittakerTransport

open WhittakerTransport DerivativeSmoothVectors

/-- Restrict the implementing equivalence to smooth vectors, transform every
word derivative, and pull back continuous Whittaker functionals. -/
theorem whittakerAutomorphism : WhittakerAutomorphismStatement.{u, h, g, w} := by
  intro 𝔤 _ _ H _ I G _ _ _ _ E _ _ π θ hθ hθi U hU
  have hUi : ∀ g v, U.symm (π g v) = π (θ.symm g) (U.symm v) := by
    intro g v
    apply U.injective
    rw [U.apply_symm_apply, hU, θ.apply_symm_apply, U.apply_symm_apply]
  have hmap : (smoothVectors I π).map U.toLinearEquiv.toLinearMap = smoothVectors I π := by
    ext v
    constructor
    · rintro ⟨w, hw, rfl⟩
      exact smooth I π θ U hU hθi hw
    · intro hv
      exact ⟨U.symm v, smooth I π θ.symm U.symm hUi hθ hv, U.apply_symm_apply v⟩
  let T := U.toLinearEquiv.ofSubmodules _ _ hmap
  have hword : ∀ Xs v, iteratedLieDerivative I π Xs (T v).val =
      U (iteratedLieDerivative I π (Xs.map (mfderiv I I (θ.symm : G → G) 1)) v.val) :=
    word I π θ U hU hθi
  refine ⟨T, fun _ => rfl, hword, ?_⟩
  intro N N' χ χ' hχ ℓ hℓ
  constructor
  · let e := toSmooth I π
    have hT : Continuous (fun v => e.symm (T (e v))) := by
      apply continuous_induced_rng.mpr
      apply continuous_pi
      intro Xs
      change Continuous (fun v => derivativeCoordinates I π (e.symm (T (e v))) Xs)
      simp only [derivativeCoordinates_apply, e, LinearEquiv.apply_symm_apply, hword]
      simp_rw [← derivativeCLM_apply]
      exact U.continuous.comp
        (derivativeCLM I π (Xs.map (mfderiv I I (θ.symm : G → G) 1))).continuous
    apply isContinuousOnSmoothVectors_of_continuous
    exact (continuous_of_isContinuousOnSmoothVectors I π ℓ hℓ.1).comp hT
  · intro n v
    obtain ⟨n', hn, hχn⟩ := hχ n
    have hTv : T (smoothRepresentation I π n.val v) = smoothRepresentation I π n'.val (T v) := by
      apply Subtype.ext
      change U (π n.val v) = π n'.val (U v)
      rw [hU, hn]
    change ℓ (T (smoothRepresentation I π n.val v)) = (χ n : ℂ) * ℓ (T v)
    rw [hTv, hχn, hℓ.2]

end Langlands.Archimedean

import Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionSubmanifoldStatement
import Langlands.AlgebraicGeometry.PointManifold.ClosedImmersionDifferential
import Langlands.AlgebraicGeometry.PointTopology.SchemeHausdorffProofs
import Langlands.Geometry.Manifold.ImmersionLeftInverse

/-! # Compact submanifolds cut out by smooth closed subschemes: proof -/

noncomputable section

open CategoryTheory AlgebraicGeometry Set Filter Topology
open scoped Manifold ContDiff

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry.PointManifold

open PointTopology Langlands.Geometry.Manifold

attribute [local instance] rationalSchemeTopology

/-- Proof of `ClosedImmersionSubmanifoldDiffeomorphStatement`. -/
theorem closedImmersionSubmanifoldDiffeomorph :
    ClosedImmersionSubmanifoldDiffeomorphStatement := by
  intro T N hT hTsep X d hX i hi M _ _ _ _ s hs hsi hsd hrange
  let := smoothSchemePointCharts hT
  let := smoothSchemePointCharts hX
  have := smoothSchemePointIsManifold hT
  have := smoothSchemePointIsManifold hX
  have : IsSeparated T.hom := hTsep
  have : IsClosedImmersion i.left := hi
  have hT2 : T2Space (RationalPoint ℂ T) := by
    let := schemePointTopology ℂ T ℂ
    have := t2Space_schemePointTopology ℂ ℂ T
    exact (rationalSchemePointHomeomorph ℂ T).isEmbedding.t2Space
  let j : RationalPoint ℂ X → RationalPoint ℂ T := fun p => p ≫ i
  have hjinj : Function.Injective j := by
    intro p q hpq
    apply Over.OverMorphism.ext
    have h := congrArg CommaMorphism.left hpq
    exact (cancel_mono i.left).1 h
  have hj : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin N → ℂ) ω j :=
    contMDiff_rationalSchemePointsMap hX hT i
  have hjemb : IsEmbedding j := isEmbedding_rationalSchemePointMap ℂ i
  have hex : ∀ x : M, ∃ p : RationalPoint ℂ X, j p = s x := fun x => (hrange (s x)).1 ⟨x, rfl⟩
  let ψf : M → RationalPoint ℂ X := fun x => Classical.choose (hex x)
  have hspec : ∀ x, j (ψf x) = s x := fun x => Classical.choose_spec (hex x)
  have hψinj : Function.Injective ψf := fun x y hxy => hsi (by rw [← hspec x, ← hspec y, hxy])
  have hψsurj : Function.Surjective ψf := by
    intro p
    obtain ⟨x, hx⟩ := (hrange (j p)).2 ⟨p, rfl⟩
    exact ⟨x, hjinj ((hspec x).trans hx)⟩
  let Φ : M ≃ RationalPoint ℂ X := Equiv.ofBijective ψf ⟨hψinj, hψsurj⟩
  have hΦ : ∀ x, Φ x = ψf x := fun _ => rfl
  have hsΦ : ∀ p, s (Φ.symm p) = j p := fun p => by
    rw [← hspec, ← hΦ, Φ.apply_symm_apply]
  have hψcont : Continuous ψf := by
    rw [hjemb.isInducing.continuous_iff]
    have : j ∘ ψf = s := funext hspec
    rw [this]
    exact hs.continuous
  have hΦcont : Continuous Φ.symm := by
    have hsemb : IsClosedEmbedding s := hs.continuous.isClosedEmbedding hsi
    rw [hsemb.isInducing.continuous_iff]
    have : s ∘ Φ.symm = j := funext hsΦ
    rw [this]
    exact hj.continuous
  have hψ : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω ψf := by
    intro x
    obtain ⟨r, hr, hrl⟩ := exists_contMDiffAt_leftInverse_of_mfderiv_injective (hj (ψf x))
      (mfderiv_rationalSchemePointsMap_injective hX hT i (ψf x))
    have hr' : ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin d → ℂ) ω r (s x) := hspec x ▸ hr
    have hev : ψf =ᶠ[𝓝 x] r ∘ s := by
      filter_upwards [hψcont.continuousAt.eventually hrl] with y hy
      rw [Function.comp_apply, ← hspec y]
      exact hy.symm
    exact (hr'.comp x (hs x)).congr_of_eventuallyEq hev
  have hψinv : ContMDiff 𝓘(ℂ, Fin d → ℂ) 𝓘(ℂ, Fin d → ℂ) ω Φ.symm := by
    intro p
    obtain ⟨r, hr, hrl⟩ := exists_contMDiffAt_leftInverse_of_mfderiv_injective (hs (Φ.symm p))
      (hsd (Φ.symm p))
    have hr' : ContMDiffAt 𝓘(ℂ, Fin N → ℂ) 𝓘(ℂ, Fin d → ℂ) ω r (j p) := hsΦ p ▸ hr
    have hev : Φ.symm =ᶠ[𝓝 p] r ∘ j := by
      filter_upwards [hΦcont.continuousAt.eventually hrl] with q hq
      rw [Function.comp_apply, ← hsΦ q]
      exact hq.symm
    exact (hr'.comp p (hj p)).congr_of_eventuallyEq hev
  exact ⟨{ toEquiv := Φ, contMDiff_toFun := hψ, contMDiff_invFun := hψinv }, hspec⟩

end Langlands.AlgebraicGeometry.PointManifold

import Langlands.Representation.RealReductive.CompactCartanDownwardVerma
import Langlands.Representation.RealReductive.ZuckermanUpwardTranslation
import Langlands.Representation.RealReductive.TensorRightDualAdjunction

/-! # Detection of nonzero vectors under upward translation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.Archimedean RealReductiveGroup UniversalEnvelopingAlgebra
open scoped TensorProduct
open private dualTensorEvaluation tensorRightDualAdjunction_eval from
  Langlands.Representation.RealReductive.TensorRightDualAdjunction

universe u v w z r

attribute [local instance 100] LieRing.ofAssociativeRing

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}

namespace GKModule

/-- The central projection onto `Y` detects each nonzero vector of `X` after
tensoring it with some vector of `F`. -/
def HasDetectingTensorProjection (X : GKModule.{u,v,w} R) (F : GKModule.{u,v,z} R)
    (Y : GKModule.{u,v,r} R) : Prop :=
  ∃ (p : X.Space ⊗[ℂ] F.Space →ₗ[ℂ] Y.Space) (s : Y.Space →ₗ[ℂ] X.Space ⊗[ℂ] F.Space)
    (e : R.envelopingCenter), (X.tensor F).IsIntertwiner Y p ∧ Y.IsIntertwiner (X.tensor F) s ∧
    (∀ y, p (s y) = y) ∧ (∀ t, s (p t) = lift ℂ (X.tensor F).lieAction e.val t) ∧
    ∀ x : X.Space, x ≠ 0 → ∃ f : F.Space, p (x ⊗ₜ[ℂ] f) ≠ 0

variable {X : GKModule.{u,v,w} R} {Y : GKModule.{u,v,r} R}

theorem IsEquivalent.centralSplitting {M : GKModule.{u,v,z} R} {χ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (h : X.IsEquivalent M) (hsplit : M.HasCentralSplitting Y χ) : X.HasCentralSplitting Y χ := by
  obtain ⟨a, haK, haL⟩ := h
  obtain ⟨p, s, e, he, hp, hs, hps, hsp⟩ := hsplit
  have hak : ∀ k x, a (X.compactAction k x) = M.compactAction k (a x) := haK
  have hal : ∀ Z x, a (X.lieAction Z x) = M.lieAction Z (a x) := haL
  refine ⟨p.comp a.toLinearMap, a.symm.toLinearMap.comp s, e, he, ⟨?_, ?_⟩, ⟨?_, ?_⟩, ?_, ?_⟩
  · intro k x
    simp only [LinearMap.comp_apply, haK, hp.1]
  · intro Z x
    simp only [LinearMap.comp_apply, haL, hp.2]
  · intro k y
    apply a.injective
    change a (a.symm (s _)) = a (X.compactAction k (a.symm (s y)))
    rw [hak, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hs.1]
  · intro Z y
    apply a.injective
    change a (a.symm (s _)) = a (X.lieAction Z (a.symm (s y)))
    rw [hal, LinearEquiv.apply_symm_apply, LinearEquiv.apply_symm_apply, hs.2]
  · intro y
    change p (a (a.symm (s y))) = y
    rw [LinearEquiv.apply_symm_apply, hps]
  · intro x
    apply a.injective
    change a (a.symm (s (p (a x)))) = a.toLinearMap _
    rw [LinearEquiv.apply_symm_apply, hsp, lift_apply_map_of_intertwines _ _ _ haL]
    rfl

/-- Dual tensor adjunction turns the reverse section into a map that
cannot kill the tensor of a nonzero vector with the entire finite factor. -/
theorem detectingTensorProjection_of_splittings {F : GKModule.{u,v,z} R}
    [FiniteDimensional ℂ F.Space] {χ ψ : R.envelopingCenter →ₐ[ℂ] ℂ}
    (hup : (X.tensor F).HasCentralSplitting Y χ)
    (hdown : (Y.tensor F.finiteDual).HasCentralSplitting X ψ)
    (hc : ∀ e : R.envelopingCenter, lift ℂ Y.lieAction e.val = χ e • 1) :
    X.HasDetectingTensorProjection F Y := by
  obtain ⟨p, s, e, he, hp, hs, hps, hsp⟩ := hup
  obtain ⟨q, i, _, _, _, hi, hqi, _⟩ := hdown
  refine ⟨p, s, e, hp, hs, hps, hsp, ?_⟩
  intro x hx
  let T : X.Space ⊗[ℂ] F.Space →ₗ[ℂ] Y.Space := tensorRightDualAdjunction.symm i
  have hT : tensorRightDualAdjunction T = i := LinearEquiv.apply_symm_apply _ _
  have hTL : ∀ Z t, T ((X.tensor F).lieAction Z t) = Y.lieAction Z (T t) := by
    apply (tensorRightDualAdjunction_intertwines_lie_iff X.lieAction F.lieAction Y.lieAction T).mpr
    rw [hT]
    exact hi.2
  have hTP (t) : T (s (p t)) = T t := by
    rw [hsp, lift_apply_map_of_intertwines _ _ _ hTL, hc, he, one_smul, Module.End.one_apply]
  by_contra! hzero
  have hi0 : i x = 0 := by
    suffices ha : tensorRightDualAdjunction T x = 0 from (congrArg (fun u => u x) hT.symm).trans ha
    apply dualTensorEvaluation.injective
    rw [map_zero]
    apply LinearMap.ext
    intro f
    rw [tensorRightDualAdjunction_eval, ← hTP, hzero, map_zero, map_zero]
    rfl
  exact hx ((hqi x).symm.trans (by rw [hi0, map_zero]))

end GKModule

namespace Zuckerman

variable (R) {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {Δ : Set (𝔱 →ₗ[ℝ] ℂ)}

set_option maxHeartbeats 600000 in
/-- The upward projection on opposite-chamber Verma cohomology detects all
nonzero vectors in every degree. -/
theorem detectingTensorProjection_lowestVermaGKModule [ConnectedSpace G]
    (t : LieSubalgebra ℂ R.kAlgebra) (q : ℕ)
    (ht : R.IsCompactCartan 𝔱) (hd : R.IsPositiveSystem 𝔱 Δ)
    {X₀ : 𝔱} (hX : R.IsRegularElement 𝔱 X₀) (hΔ : Δ = R.positiveRootsOf 𝔱 X₀)
    {lam μ : 𝔱 →ₗ[ℝ] ℂ} (hpos : Δ = R.positiveRootsOfForm 𝔱 lam)
    (hint : R.IsAnalyticallyIntegral 𝔱 (lam - rho Δ)) (hμ : R.IsAnalyticallyIntegral 𝔱 μ)
    {F : GKModule.{u,v,w} R} [FiniteDimensional ℂ F.Space] {f : F.Space}
    (hf : R.IsCyclicFullHighestWeightVector Δ F.lieAction μ f) :
    (lowestVermaGKModule R Δ X₀ lam t q).HasDetectingTensorProjection F
      (lowestVermaGKModule R Δ X₀ (lam + μ) t q) := by
  have hI := R.isInnerType_of_connectedSpace
  have him := R.re_eq_zero_of_isAnalyticallyIntegral_sub_rho ht hd hint
  have hdom : R.IsDominant 𝔱 Δ lam := by
    rw [hpos]
    exact fun _ h => h.2.le
  have hup := R.hasCentralLieSplitting_compactCartanLowestVerma_tensor hI ht hd hX hΔ
    him hpos (R.re_eq_zero_of_isAnalyticallyIntegral ht hμ) hf
  have hdown := R.hasDownwardVermaSplitting ht hd hX hΔ him hdom (F := F) hf
  unfold HasDownwardVermaSplitting at hdown
  let : FiniteDimensional ℂ F.finiteDual.Space := inferInstanceAs (FiniteDimensional ℂ (Module.Dual ℂ F.Space))
  exact GKModule.detectingTensorProjection_of_splittings
    ((isEquivalent_tensor_gkModule (R.compactCartanLowestVermaAction Δ X₀ lam) F t q).centralSplitting
      (hasCentralSplitting_gkModule t q hI hup))
    ((isEquivalent_tensor_gkModule (R.compactCartanLowestVermaAction Δ X₀ (lam + μ)) F.finiteDual t q).centralSplitting
      (hasCentralSplitting_gkModule t q hI hdown))
    (lowestVermaModule_central R t q hI ht hd hX hΔ (lam + μ))

end Zuckerman

end Langlands.RealReductive

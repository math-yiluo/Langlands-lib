import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviQuotientShift
import Langlands.Representation.NormalizedIntertwining.Archimedean.LeviTransformInduced
import Langlands.Representation.NormalizedIntertwining.Archimedean.DistributionTransformLinear
import Langlands.Representation.NormalizedIntertwining.Archimedean.StageTensor

/-!
# Injectivity of a Levi distribution map

Blockwise injectivity gives left inverses on the images of the block principal series.
Their product recovers each compact slice of the input to the Levi distribution map.
-/

noncomputable section

open scoped Manifold ContDiff Matrix.Norms.Operator
open MeasureTheory

namespace Langlands.NormalizedIntertwining.Archimedean

open Langlands.GeneralLinear Langlands.Archimedean BlockShape StageTensor

set_option backward.isDefEq.respectTransparency false

variable {F : Type} [RCLike F] {N : ℕ} {B : BlockShape N}
  [∀ n : ℕ, MeasurableSpace (unitaryCompact F n)] [∀ n : ℕ, BorelSpace (unitaryCompact F n)]
  {r : Fin B.length → ℕ}
  {D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F)}
  {c : ∀ i, Fin (r i) → ℂ} {ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))}

/-- Every block distribution has trivial kernel on its `K_i`-finite principal series. -/
def HasInjectiveLeviDistributions (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (D : ∀ i, Fin (r i) → List (Matrix (Fin (B.size i)) (Fin (B.size i)) F))
    (c : ∀ i, Fin (r i) → ℂ) (ν : ∀ i, Fin (r i) → Measure (unitaryCompact F (B.size i))) :
    Prop :=
  ∀ i, ∀ w ∈ kFiniteFunctions (principalSeries F (B.size i) (χ i)) (unitaryCompact F (B.size i)),
    distributionTransform F (D i) (c i) (ν i) w = 0 → w = 0

set_option maxHeartbeats 800000 in
/-- Injectivity on the block principal series implies injectivity of the induced Levi map. -/
theorem IsLeviQuotient.toLinearMap_injective_of_distributions
    {π : Blocks F B} {πt : Blocks F (singletons N)}
    (hQ : IsLeviQuotient B π πt D c ν)
    (χt : Fin N → Langlands.GeneralLinear 1 F →* ℂˣ)
    (χ : Fin B.length → ℕ → Fˣ → ℂ)
    (hχt : ∀ p (v : (πt p).KFinite) g, v.val g = (χt p g : ℂ) * v.val 1)
    (hχχ : ∀ l (j : Fin (B.size l)) (x : Fˣ),
      (χt (B.index l j) (GeneralLinear.scalar x) : ℂ) = χ l j x)
    (hT : HasInjectiveLeviDistributions χ D c ν)
    (s : Fin B.length → ℂ) (u : Fin (singletons N).length → ℂ)
    (hu : u = singletonParameter B s) : Function.Injective (hQ.toLinearMap s u hu) := by
  classical
  subst u
  let Z (i : Fin B.length) :=
    kFiniteFunctions (principalSeries F (B.size i) (χ i)) (unitaryCompact F (B.size i))
  let T (i : Fin B.length) : Z i →ₗ[ℂ] (Langlands.GeneralLinear (B.size i) F → ℂ) :=
    { toFun := fun w => distributionTransform F (D i) (c i) (ν i) w.val
      map_add' := fun w v =>
        distributionTransform_add (D i) (c i) (ν i) (hQ.finite i) w.2.1.1 v.2.1.1
      map_smul' := fun a w => distributionTransform_smul (D i) (c i) (ν i) w.2.1.1 a }
  have hker (i : Fin B.length) : LinearMap.ker (T i) = ⊥ :=
    LinearMap.ker_eq_bot'.mpr fun w hw => Subtype.ext (hT i w.val w.2 hw)
  choose S hS using fun i => LinearMap.exists_leftInverse_of_injective (T i) (hker i)
  let L (i : Fin B.length) := (Z i).subtype ∘ₗ S i
  apply LinearMap.ker_eq_bot.mp
  apply LinearMap.ker_eq_bot'.mpr
  intro f hf
  have hzero : leviDistributionTransform B D c ν f.val = 0 := congrArg Subtype.val hf
  have hs (κ : Langlands.GeneralLinear N F) (hκ : κ ∈ unitaryCompact F N) :
      slice B s f.val κ = 0 := by
    obtain ⟨J, _, a, w, hw, hsum⟩ := exists_slice_eq_sum_prod χt χ hχt hχχ s f.2 hκ
    have htrans := slice_leviDistributionTransform_eq_sum_prod D c ν hQ.skew hQ.finite s
      (smooth_of_mem_inducedKFinite f) hκ a w (fun j i => (hw j i).1.1) hsum
    have hrecovered : tensorMap L (slice B s (leviDistributionTransform B D c ν f.val) κ) =
        slice B s f.val κ := by
      rw [htrans, map_sum]
      funext m
      rw [Finset.sum_apply, hsum m]
      apply Finset.sum_congr rfl
      intro j _
      rw [map_smul, Pi.smul_apply, smul_eq_mul, tensorMap_prod]
      congr 1
      apply Finset.prod_congr rfl
      intro i _
      have h := congrArg Subtype.val (LinearMap.congr_fun (hS i) (⟨w j i, hw j i⟩ : Z i))
      exact congrFun h (m i)
    have hz : slice B s (leviDistributionTransform B D c ν f.val) κ = 0 := by
      rw [hzero]
      funext m
      simp [slice]
    rw [hz, map_zero] at hrecovered
    exact hrecovered.symm
  apply Subtype.ext
  funext g
  obtain ⟨v, m, k, rfl⟩ := exists_unipotent_mul_levi_mul_compact (B := B) g
  have hcov : f.val ∈ covariantFunctions πt (singletonParameter B s) := f.2.1.2 []
  have hv : v.val ∈ (singletons N).unipotentSubgroup F := by
    rw [singletons_unipotentSubgroup]
    exact B.unipotentSubgroup_le_upperUnipotent v.2
  change f.val (v.val * B.leviEmbedding F m * k.val) = 0
  rw [mul_assoc, hcov.1 _ hv]
  have h := congrFun (hs k.val k.2) m
  change (inducingCharacter B s m)⁻¹ * f.val (B.leviEmbedding F m * k.val) = 0 at h
  exact (mul_eq_zero.mp h).resolve_left (inv_ne_zero (PrincipalSeries.inducingCharacter_ne_zero s m))

end Langlands.NormalizedIntertwining.Archimedean

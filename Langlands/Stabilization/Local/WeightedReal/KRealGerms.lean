import Langlands.Endoscopy.GeometricTransfer.KSupport
import Langlands.Endoscopy.GeometricTransfer.KMeasure
import Langlands.Endoscopy.GeometricTransfer.ArchTranspose

/-! # Local orbital representatives on a real K-space -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open Langlands.GroupScheme Langlands.Endoscopy
open SimultaneousTransfer GeometricTransfer Transfer.Archimedean
open scoped CategoryTheory.MonObj Manifold ContDiff TensorProduct
  SimultaneousTransfer.PointInstances Transfer.Archimedean

set_option autoImplicit false

namespace Langlands.Stabilization.Local.WeightedReal

variable {K : MW.KSpace} (C : KOrbital.Data K) (O : Set K.points)

/-- The common Haar coordinate of a measured test, evaluated at all strongly
regular indices. The orbital integrals use the neutral centralizer. -/
def kRegularValues : KOrbital.I C ⊗[ℂ] KOrbital.Mes C →ₗ[ℂ]
    ((Σ i, Regular (K.θ i)) → ℂ) :=
  LinearMap.pi fun p => ((KOrbital.invariant C).tests.eval ⟨p.1, p.2⟩).comp
    (KOrbital.testCoord C (KOrbital.I C)).toLinearMap

/-- A family vanishes locally over `O` if it vanishes in each component
where a nonnegative smooth invariant function, zero over `O`, is below one. -/
def kRegularNull : Submodule ℂ ((Σ i, Regular (K.θ i)) → ℂ) where
  carrier := {F | ∀ i : K.family.Index,
    letI := (C i).affine
    letI := (C i).finiteType
    letI := (C i).norm
    letI := (C i).normedSpace
    letI := (C i).charts
    ∃ q : (K.family.component i).points → ℝ,
      ContMDiff 𝓘(ℝ, (C i).V) 𝓘(ℝ, ℝ) ∞ q ∧ (∀ x, 0 ≤ q x) ∧
      (∀ (p : Regular (K.θ i)) x, q ((rationalTwist (K.θ i)).conj x p.val) = q p.val) ∧
      (∀ x ∈ overSemisimple (K.θ i) (KOrbital.part O i), q x = 0) ∧
      ∀ p : Regular (K.θ i), q p.val < 1 → F ⟨i, p⟩ = 0}
  zero_mem' := by
    intro i
    let _ := (C i).affine
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    exact ⟨fun _ => 0, contMDiff_const, fun _ => le_rfl, fun _ _ => rfl, fun _ _ => rfl,
      fun _ _ => rfl⟩
  add_mem' := by
    intro F G hF hG i
    let _ := (C i).affine
    let _ := (C i).finiteType
    let _ := (C i).norm
    let _ := (C i).normedSpace
    let _ := (C i).charts
    obtain ⟨q, hq, hqn, hqi, hqz, hf⟩ := hF i
    obtain ⟨r, hr, hrn, hri, hrz, hg⟩ := hG i
    refine ⟨fun x => q x + r x, hq.add hr, fun x => add_nonneg (hqn x) (hrn x),
      fun p x => congrArg₂ (· + ·) (hqi p x) (hri p x),
      fun x hx => by simp only [hqz x hx, hrz x hx, zero_add], ?_⟩
    intro p hp
    rw [Pi.add_apply, hf p (lt_of_le_of_lt (le_add_of_nonneg_right (hrn _)) hp),
      hg p (lt_of_le_of_lt (le_add_of_nonneg_left (hqn _)) hp), zero_add]
  smul_mem' := by
    intro a F hF i
    obtain ⟨q, hq, hqn, hqi, hqz, hf⟩ := hF i
    exact ⟨q, hq, hqn, hqi, hqz, fun p hp => by rw [Pi.smul_apply, hf p hp, smul_zero]⟩

/-- The germ of the regular orbital values of a measured invariant test. -/
def kRegularGerm := (kRegularNull C O).mkQ.comp (kRegularValues C)

/-- The germs admitting a local invariant test representative. -/
abbrev kOrbitalGerms := LinearMap.range (kRegularGerm C O)

/-- The geometric pairing on the common Haar line. -/
def kLocalPairing := KOrbital.pairing C (D := ↥(KOrbital.geomOver C O)) (V := KOrbital.I C)
  ((KOrbital.invariant C).pairMap (KOrbital.geomOver C O))

/-- The local extension by representatives in MW V.1.3, V.1.9 and V.1.11.
The pairing on all geometric distributions over `O` factors uniquely
through the regular germ, with the common measure and its dual contracted. -/
def KRealGermsStatement : Prop :=
  ∀ (K : MW.KSpace) (C : KOrbital.Data K) (O : Set K.points),
    (∀ f g : KOrbital.I C ⊗[ℂ] KOrbital.Mes C,
      kRegularValues C f - kRegularValues C g ∈ kRegularNull C O →
      ∀ d : KOrbital.geomOver C O ⊗[ℂ] KOrbital.DualMes C,
        kLocalPairing C O d f = kLocalPairing C O d g) ∧
    ∃! T : kOrbitalGerms C O →ₗ[ℂ] Module.Dual ℂ
        (KOrbital.geomOver C O ⊗[ℂ] KOrbital.DualMes C),
      (∀ f d, T ((kRegularGerm C O).rangeRestrict f) d = kLocalPairing C O d f) ∧
      ∀ (f : KOrbital.I C) (n : KOrbital.Mes C)
        (δ : KOrbital.geomOver C O) (m : KOrbital.DualMes C),
        T ((kRegularGerm C O).rangeRestrict (f ⊗ₜ[ℂ] n)) (δ ⊗ₜ[ℂ] m) = m n * δ.val f

end Langlands.Stabilization.Local.WeightedReal

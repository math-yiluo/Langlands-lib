import Langlands.Endoscopy.Archimedean.OmegaSpectralType
import Langlands.Endoscopy.Archimedean.SpectralRows

/-! # From a Levi spectral type to its ambient type -/

noncomputable section
namespace Langlands.Endoscopy.Archimedean
open Langlands.RealReductive SpectralChamber PW.Levi

universe u v w r s d

/-- The affine identification of fixed forms for a reflection subsystem
induces the finite-fibre map to ambient spectral types. The ambient orbit
of each parameter computes exactly this map. -/
def LeviSpectralTypeStatement : Prop :=
  ∀ {ι : Type u} {M : Type v} {N : Type w} [AddCommGroup M] [Module ℝ M]
    [AddCommGroup N] [Module ℝ N] (P : RootPairing ι ℝ M N) [Finite ι]
    [P.IsCrystallographic] (f : Module.Dual ℝ M), (∀ i, f (P.root i) ≠ 0) →
    ∀ θ : P.Aut, (∀ i, 0 < f (P.root i) ↔ 0 < f (θ • P.root i)) →
    ∀ {J : Type r} {N' : Type s} [AddCommGroup N'] [Module ℝ N']
      (Q : RootPairing J ℝ M N') (τ : Q.Aut),
      (∀ i, ∃ j, Q.reflection i = P.reflection j) → (∀ m : M, τ • m = θ • m) →
      ∀ κ κL : M →ₗ[ℝ] ℂ,
        (∀ w : P.weylGroup, ∀ m, κ (w • m) = κ m) →
        (∀ w : Q.weylGroup, ∀ m, κL (w • m) = κL m) →
        (∀ m, (κL - κ) (θ • m) = (κL - κ) m) →
        ∃ q : ParameterMap (fixedWeyl Q τ) (fixedWeyl P θ) (FixedForm Q τ) (FixedForm P θ),
          (∀ w (m : M), (q.inclusion w).val • m = w.val • m) ∧
          (∀ y, κ + (q.identify y).val = κL + y.val) ∧
          (∀ t, {s | q.orbit s = t}.Finite) ∧
          ∀ {L : Type d} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L]
            (H : LieSubalgebra ℂ L) (C : SpectralCartan Q H) χ (s : SpectralType Q τ),
            C.HasType κL χ s → ∀ Λ, IsHarishChandraParameter H Λ χ →
            ∀ y : FixedForm P θ, typeOf P θ y = q.orbit s ↔ InOrbit P (C.coords Λ) (κ + y.val)

end Langlands.Endoscopy.Archimedean

import Langlands.Ngo.Local.FixedWeilDescent
import Langlands.Ngo.Local.TameBranchReduction
import Langlands.Ngo.Local.TameCanonical

/-! # The tame component map on generic fixed Weil points -/

noncomputable section

namespace Langlands.Ngo.Local

open scoped TensorProduct
open GroupScheme CommutativeAlgebra.NormalizedCover Langlands.LocalField.TameLaurent
open Multiplicative Representation

universe u v w t z

/-- A point fixed under the image of inertia, viewed as an invariant character. -/
def inertiaFixedPoint {K X : Type u} [Field K] [AddCommGroup X]
    {W : Type w} [Group W] {I : Type t} [Group I]
    (τ : W →* (X ≃ₗ[ℤ] X)) (π : I →* W) (α : Representation ℤ I X)
    (hα : ∀ i m, α i m = τ (π i) m) (q : fixedTorusPoints τ π.range K) :
    fixedDualPoints α K :=
  ⟨q.val, fun i m => by rw [hα]; exact q.property (π i) ⟨i, rfl⟩ m⟩

/-- The component map is determined by the norm formula in any tame coordinate.
Its kernel is the inverse image of the neutral integral sections of the normalization. -/
def TameWeilQuotientStatement : Prop :=
  ∀ {K : Type u} {L : Type v} [Field K] [Field L]
    [Algebra (LaurentSeries K) L] [Algebra (PowerSeries K) L]
    [IsScalarTower (PowerSeries K) (LaurentSeries K) L]
    [FiniteDimensional (LaurentSeries K) L] [IsGalois (LaurentSeries K) L]
    {C X : Type u} [CommRing C] [Algebra (PowerSeries K) C] [Module.Finite (PowerSeries K) C]
    [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] {Y : Type z} [AddCommGroup Y]
    {W : Type w} [Group W] [Finite W] {I : Type t} [Group I]
    (ρ : W →* (C →ₐ[PowerSeries K] C)) (τ : W →* (X ≃ₗ[ℤ] X))
    (x : LaurentSeries K ⊗[PowerSeries K] C →ₐ[LaurentSeries K] L)
    (θ : I →* (L ≃ₐ[LaurentSeries K] L)) (π : I →* W)
    (α : Representation ℤ I X) (β : Representation ℤ I Y) (e : Y ≃ₗ[ℤ] (X →ₗ[ℤ] ℤ))
    (hα : ∀ i m, α i m = τ (π i) m),
    (∀ i y m, e (β i y) (α i m) = e y m) →
    Module.finrank (LaurentSeries K) (LaurentSeries K ⊗[PowerSeries K] C) = Nat.card W →
    Function.Injective (fun w => x.comp (genericAction (LaurentSeries K) ρ w)) →
    Function.Surjective θ → (∀ i a, θ i (x a) = x (genericAction (LaurentSeries K) ρ (π i) a)) →
    Function.Injective (generic (PowerSeries K) (LaurentSeries K) C) →
    (∃ (c : Coordinates K L) (ζ : Kˣ) (g : I),
      IsPrimitiveRoot (ζ : K) (Module.finrank (LaurentSeries K) L) ∧ IsGenerator c ζ (θ g)) →
    letI := (PowerSeries.constantCoeff : PowerSeries K →+* K).toAlgebra
    ∀ (r : algebra (PowerSeries K) (LaurentSeries K) C →ₐ[PowerSeries K]
        integralClosure (PowerSeries K) L) (s : integralClosure (PowerSeries K) L →ₐ[PowerSeries K] K),
      (∀ b, (r b : L) = x b) →
      ∀ h : ∀ w ∈ π.range, ∀ b, s (r (action (LaurentSeries K) ρ w b)) = s (r b),
      let σ := action (LaurentSeries K) ρ
      let pull := FixedWeil.coverMapHom ρ σ τ (pullback (PowerSeries K) (LaurentSeries K) C)
        (action_pullback (LaurentSeries K) ρ) (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K))
      let res := FixedWeil.map σ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
        (Algebra.ofId (PowerSeries K) (LaurentSeries K)))
      let red := FixedWeil.map σ τ (CommAlgCat.ofHom (R := CommRingCat.of (PowerSeries K))
        (Algebra.ofId (PowerSeries K) K))
      let ev := neronEvaluation σ τ π.range (s.comp r) h K
      ∃! f : FixedWeil.points ρ τ (CommAlgCat.of (CommRingCat.of (PowerSeries K)) (LaurentSeries K)) →*
          Multiplicative β.Coinvariants, Function.Surjective f ∧
        (∀ (d : Coordinates K L) (η : Kˣ) (i : I),
          IsPrimitiveRoot (η : K) (Module.finrank (LaurentSeries K) L) → IsGenerator d η (θ i) →
          ∀ p y, f p = ofAdd (Coinvariants.mk β y) ↔
            tameRepresents d η (α i) (weilGenericEval ρ τ x p) (e y)) ∧
        ∀ p, f p = 1 ↔ ∃ q, res q = pull p ∧
          fixedTorusSpecPoint α (inertiaFixedPoint τ π α hα (ev (red q))) ∈
            connectedComponent (fixedTorusSpecPoint α (1 : fixedDualPoints α K))

end Langlands.Ngo.Local

import Langlands.Geometry.Building.UnramifiedDepth.Finite.CoefficientFields
import Langlands.Geometry.Building.TameDescent.FiniteExtensionLocalFieldAgreement
import Langlands.Geometry.Building.TameDescent.GaloisActionProof
import Langlands.Geometry.Building.LocalFieldOrderRingEquiv
import Mathlib.RingTheory.LocalRing.RingHom.Basic

/-! # Lifting an automorphism of a finite extension to the maximal unramified field -/

noncomputable section
universe u
open Langlands.Geometry.Building Langlands.LocalField Langlands.LocalGalois
open Langlands.LocalGalois.Separable
open scoped ValuativeRel

namespace Langlands.Endoscopy.Weighted.Facet.GaloisTransport

variable {F l : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [Field l] [ValuativeRel l] [TopologicalSpace l]
  [IsNonarchimedeanLocalField l]

/-- Apply the finite unramified comparison to the degree-one extension given by
the inverse isomorphism. This supplies compatible lifts to both coefficient fields. -/
private theorem lift_isomorphism (s : l ≃+* F) (hs : IsValuativeRingEquiv s.symm) :
    ∃ (e : inertiaFixedField l ≃+* inertiaFixedField F)
      (f : SeparableClosure l ≃+* SeparableClosure F),
      (∀ x, e (algebraMap l (inertiaFixedField l) x) = algebraMap F (inertiaFixedField F) (s x)) ∧
      (∀ x, MaximalUnramified.valuation F (e x) = MaximalUnramified.valuation l x) ∧
      (algebraMap (inertiaFixedField F) (SeparableClosure F)).comp e.toRingHom =
        f.toRingHom.comp (algebraMap (inertiaFixedField l) (SeparableClosure l)) ∧
      ∀ z, algebraicExtensionAddValuation F (SeparableClosure F) (f z) =
        algebraicExtensionAddValuation l (SeparableClosure l) z := by
  let : Algebra F l := s.symm.toRingHom.toAlgebra
  let : FiniteDimensional F l := Module.Finite.of_surjective (Algebra.linearMap F l) s.symm.surjective
  have h : IsRamificationIndex F l 1 := by
    intro t
    rw [Nat.cast_one, one_mul]
    exact localFieldOrder_ringEquiv s.symm hs t
  let : Algebra l (SeparableClosure F) :=
    ((algebraMap F (SeparableClosure F)).comp s.toRingHom).toAlgebra
  let : Algebra l (inertiaFixedField F) :=
    ((algebraMap F (inertiaFixedField F)).comp s.toRingHom).toAlgebra
  let : IsScalarTower F l (SeparableClosure F) := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = algebraMap F (SeparableClosure F) (s (s.symm x))
    rw [s.apply_symm_apply]
  let : IsScalarTower F l (inertiaFixedField F) := IsScalarTower.of_algebraMap_eq fun x => by
    change _ = algebraMap F (inertiaFixedField F) (s (s.symm x))
    rw [s.apply_symm_apply]
  let : IsScalarTower l (inertiaFixedField F) (SeparableClosure F) :=
    IsScalarTower.of_algebraMap_eq fun x =>
      IsScalarTower.algebraMap_apply F (inertiaFixedField F) (SeparableClosure F) (s x)
  let e := h.inertiaFixedFieldEquiv
  let f := finiteUnramifiedSeparableClosureEquiv (F := F) (l := l)
  exact ⟨e.toRingEquiv, f.toRingEquiv, e.commutes, h.inertiaFixedFieldEquiv_valuation e,
    h.inertiaFixedFieldEquiv_commutes, h.separableClosureEquiv_addValuation f⟩

variable [Algebra F l] [FiniteDimensional F l]

open private galois_isValuativeRingEquiv from
  Langlands.Geometry.Building.TameDescent.GaloisActionProof

/-- Spectral uniqueness makes every automorphism over the ground field valuative. -/
theorem valuative (hval : IsValuationExtension F l) (σ : l ≃ₐ[F] l) :
    IsValuativeRingEquiv σ.toRingEquiv :=
  galois_isValuativeRingEquiv F l hval σ

local notation "K" => inertiaFixedField l
local notation "Ω" => SeparableClosure l

/-- The lift is over `F` and preserves the two normalizations used for upper depths. -/
theorem lift_automorphism [Algebra F (inertiaFixedField l)] [IsScalarTower F l (inertiaFixedField l)]
    (hval : IsValuationExtension F l) (σ : l ≃ₐ[F] l) :
    ∃ (e : K ≃ₐ[F] K) (f : Ω ≃+* Ω),
      (∀ x, algebraMap l K (σ x) = e (algebraMap l K x)) ∧
      (∀ x, MaximalUnramified.valuation l (e x) = MaximalUnramified.valuation l x) ∧
      (algebraMap K Ω).comp e.toRingHom = f.toRingHom.comp (algebraMap K Ω) ∧
      ∀ z, algebraicExtensionAddValuation l Ω (f z) = algebraicExtensionAddValuation l Ω z := by
  obtain ⟨e, f, he, hν, hf, hv⟩ := lift_isomorphism σ.toRingEquiv (valuative hval σ.symm)
  have hbase (x : F) : e (algebraMap F K x) = algebraMap F K x := by
    rw [IsScalarTower.algebraMap_apply F l K, he]
    exact congrArg (algebraMap l K) (σ.commutes x)
  exact ⟨{ e with commutes' := hbase }, f, fun x => (he x).symm, hν, hf, hv⟩

end Langlands.Endoscopy.Weighted.Facet.GaloisTransport

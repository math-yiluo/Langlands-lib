import Langlands.Stabilization.Elliptic.TorusShaPlaces
import Langlands.Stabilization.Elliptic.TorusShaPairing

/-! # Finite-level duality for the cokernel of the idèles in idèle classes tensored with a
lattice -/

noncomputable section

namespace Langlands.Stabilization.Elliptic.TorusShaFinite

open _root_.CategoryTheory NumberField IsDedekindDomain
open Langlands.ClassFieldTheory.Global Langlands.GaloisCohomology IdeleTensorSupport
open TorusShaImage TorusShaPlaces TorusShaPairing KerOneFiniteLevel Langlands.Stabilization.Coefficient
open scoped _root_.CategoryTheory.MonoidalCategory

set_option autoImplicit false

variable {F : Type} [Field F] [NumberField F] (K : IntermediateField F (AlgebraicClosure F))
  [FiniteDimensional F K] [IsGalois F K] [NumberField K]

/-- Invariants of `C_K ⊗ X` modulo the image of the invariants of `J_K ⊗ X`. -/
abbrev Cokernel (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K)) :=
  (relativeIdeleClassRepresentation F K ⊗ X : Rep _ _).ρ.invariants ⧸
    LinearMap.range ((Rep.invariantsFunctor _ _).map (ideleQuotientCoefficients F K ⊗ₘ 𝟙 X)).hom

/-- **Finite-level image computation**, with the decomposition subgroups of the standard
embedding: the cokernel is first homology modulo the corestrictions. -/
def cokernelHomologyEquiv (hreal : RealFundamentalClassStatement.{0})
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X] :
    Cokernel K X ≃+ (groupHomology.H1 X ⧸ CharacterDuality.coresRange X (decomp K)) :=
  letI : ∀ i, Fintype ((K ≃ₐ[F] K) ⧸ blockSubgroup (wf K) (wi K) i) :=
    fun _ => Fintype.ofFinite _
  letI : ∀ i, Fintype (blockSubgroup (wf K) (wi K) i) := fun _ => Fintype.ofFinite _
  (cokernelEquiv (wf K) (wi K) (comap_wi K) X (exists_lift_inr K hreal)).trans
    (QuotientAddGroup.quotientAddEquivOfEq (iSup_range_cores_eq K X))

variable {M : Type} [AddCommGroup M] {ρ : Representation ℤ Gal(AlgebraicClosure F/F) M}

/-- **Finite-level duality**: the cokernel is the character group of the localization kernel of
the dual torus. -/
def cokernelCharEquiv (hreal : RealFundamentalClassStatement.{0})
    (X : Rep.{0} NormalizedTwoCocycle.CoefficientScalars.{0} (K ≃ₐ[F] K))
    [Module.Free NormalizedTwoCocycle.CoefficientScalars.{0} X]
    [Module.Finite NormalizedTwoCocycle.CoefficientScalars.{0} X] {e : X ≃+ M}
    (hρ : IsOpen (ρ.ker : Set Gal(AlgebraicClosure F/F)))
    (he : ∀ σ x, e (X.ρ (res K σ) x) = ρ σ (e x)) (hE : (res (F := F) K).ker ≤ ρ.ker) :
    Cokernel K X ≃ AddChar (kerOne ρ hρ) ℂ :=
  letI : Finite (groupHomology.H1 X) := finite_H1 X
  letI : Finite (groupHomology.H1 X ⧸ CharacterDuality.coresRange X (decomp K)) :=
    Finite.of_surjective _ (QuotientAddGroup.mk_surjective)
  (cokernelHomologyEquiv K hreal X).toEquiv.trans
    ((homologyPairing X (decomp K)).trans (precompose (kerOneEquiv hρ he hE).symm))

end Langlands.Stabilization.Elliptic.TorusShaFinite

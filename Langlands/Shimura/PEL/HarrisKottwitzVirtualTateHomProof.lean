import Langlands.Shimura.PEL.HarrisKottwitzVirtualTateHom
import Langlands.Shimura.PEL.HarrisKottwitzVirtualHondaTatePrimeActionProof
import Langlands.AbelianScheme.VirtualTateProduct
import Langlands.AbelianScheme.RationalTateBimoduleFrame
import Langlands.AbelianScheme.RationalTateSimultaneousIntertwiner
import Batteries.Tactic.OpenPrivate

/-! # Tate comparison and rational descent for virtual morphisms -/

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel
open scoped TensorProduct

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData Tate.PrimeAdic Langlands.AbelianVariety
open HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
open private FixedTuple.traitGeometricResidueChar FixedTuple.traitGeometricSpectrumChar from
  Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualGenuineFrobenius

section Twists

variable {K : Type} [Field K] [NumberField K]
    {p : ℕ} [Fact p.Prime] {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

local notation "pt" => Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))

private theorem twist_centralizer (X : VirtualTwist v r) (ℓ : ℕ) [Fact ℓ.Prime] (hne : ℓ ≠ p) :
    let F := rationalEndAction (pt) ℓ X.abelian (endPToEnd0 p X.abelian X.frobeniusP)
    linearIntertwiners F F ≤ (extendRationalTateHomMapAt X.abelian X.abelian ℓ (pt)).range := by
  rw [X.rational_frobeniusP]
  intro F f hf
  have hc : Commute f F := LinearMap.ext (mem_linearIntertwiners_iff.mp hf)
  obtain ⟨z, hz⟩ := (virtualTwistTate X ℓ hne).2 f hc
  let e := (End.linearEquiv (R := ℚ) (X := Rationalization.of X.abelian)).baseChange
    ℚ ℚ_[ℓ] (End0 X.abelian) (Hom0 X.abelian X.abelian)
  let a := AlgHom.liftEquiv ℚ ℚ_[ℓ] (End0 X.abelian)
    (Module.End ℚ_[ℓ] (Rational X.abelian (pt) ℓ)) (rationalEndAction (pt) ℓ X.abelian)
  have h : (extendRationalTateHomMapAt X.abelian X.abelian ℓ (pt)).comp e.toLinearMap =
      a.toLinearMap := by
    apply TensorProduct.AlgebraTensorModule.ext
    intro c y
    rfl
  exact ⟨e z, (LinearMap.congr_fun h z).trans hz⟩

/-- The mixed Tate comparison follows from the centralizer comparison for a product. -/
theorem virtualTwistTateHom (X Y : VirtualTwist v r) (ℓ : ℕ) [Fact ℓ.Prime] :
    VirtualTwistTateHomStatement X Y ℓ := by
  intro hne
  rw [← X.rational_frobeniusP, ← Y.rational_frobeniusP]
  rcases X with ⟨hr, A, φ, hφ, u⟩
  rcases Y with ⟨_, B, ψ, hψ, w⟩
  have he : ψ = φ := hψ.trans hφ.symm
  subst he
  exact virtualFrobenius_intertwiners_le_range_of_centralizers (A := A) (B := B) (pt) ℓ
    (FixedTuple.traitGeometricSpectrumChar (v := v)) r hφ u w fun P t =>
      twist_centralizer (v := v) ⟨hr, P, _, hφ, t⟩ ℓ hne

end Twists

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    [Algebra L K] {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n
      (harrisCMSection E (algebraMap L K) τ₀)}
    {p : ℕ} [Fact p.Prime] {P : Prerequisites.{0}}
    {v : FinitePlacesAbove K (rationalPrimePlace p)} {r : ℕ}

local notation "pt" => Over.mk (𝟙 (Spec (.of (LocalResidueClosure v.1))))

/-- A simultaneous Tate conjugacy at one away prime suffices for an unpolarized rational
isomorphism respecting both virtual Frobenius and the entire algebra action. -/
theorem VirtualDatum.exists_intertwiner_of_tate (X Y : VirtualDatum C P v r)
    (ℓ : ℕ) [Fact ℓ.Prime] (hℓ : ℓ ≠ p)
    (g : Rational X.abelian (pt) ℓ ≃ₗ[ℚ_[ℓ]] Rational Y.abelian (pt) ℓ)
    (hf : ∀ x, g (rationalEndAction (pt) ℓ X.abelian X.frobenius x) =
      rationalEndAction (pt) ℓ Y.abelian Y.frobenius (g x))
    (ha : ∀ a x, g (rationalEndAction (pt) ℓ X.abelian (X.action a) x) =
      rationalEndAction (pt) ℓ Y.abelian (Y.action a) (g x)) :
    ∃ e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian,
      X.Intertwines Y e.hom := by
  let κ := LocalResidueClosure v.1
  let k₀ := ResidueField (CMIntegralTraitRing v.1)
  let := placeClosedResidueAlgebra v.1
  let := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed κ := IsAlgClosure.isAlgClosed k₀
  let : CharP κ p := FixedTuple.traitGeometricResidueChar (v := v)
  have hℓk : (ℓ : κ) ≠ 0 := by
    intro h
    exact hℓ ((Nat.prime_dvd_prime_iff_eq Fact.out Fact.out).mp
      ((CharP.cast_eq_zero_iff κ p ℓ).mp h)).symm
  let := (RationalTateBimoduleFrame.rank X.abelian ℓ X.dimension hℓk).1
  have hfg : g.toLinearMap ∈ linearIntertwiners (rationalEndAction (pt) ℓ X.abelian X.frobenius)
      (rationalEndAction (pt) ℓ Y.abelian Y.frobenius) := mem_linearIntertwiners_iff.mpr hf
  have hg := virtualTwistTateHom X.toVirtualTwist Y.toVirtualTwist ℓ hℓ hfg
  obtain ⟨F, hF⟩ := RationalTateIsomorphism.exists_simultaneous_intertwiner (pt) ℓ
    (extendRationalTateHomMapAt_injective_at_identity X.abelian Y.abelian ℓ hℓk) g hg
  refine ⟨F.toIso ℓ hℓk, (mem_rationalIntertwiners_iff X.frobenius Y.frobenius).mp
    (hF _ _ hfg), fun a => ?_⟩
  exact (mem_rationalIntertwiners_iff (X.action a) (Y.action a)).mp
    (hF _ _ (mem_linearIntertwiners_iff.mpr (ha a)))

end Langlands.Shimura.PEL.KottwitzPointCount

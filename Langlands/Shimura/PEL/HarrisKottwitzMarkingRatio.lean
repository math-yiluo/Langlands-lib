import Langlands.Shimura.PEL.HarrisKottwitzChangeSimilarity
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionComparison

/-! # Comparing polarizations on a common underlying virtual object -/

noncomputable section

open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData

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
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {γ : D.rationalInvolution.similitudes}

local notation "S" => D.similitudeSubfield γ

namespace VirtualDatum

/-- The pulled back polarization divided by the original polarization. -/
def polarizationRatio (X Y : VirtualDatum C P v r)
    (e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian) :
    Rationalization.of X.abelian ≅ Rationalization.of X.abelian :=
  ((e.trans (Y.dualWitness.rationalPolarizationIso P Y.isPolarization)).trans
    (X.dualWitness.rationalMapIso P Y.dualWitness e)).trans
    (X.dualWitness.rationalPolarizationIso P X.isPolarization).symm

variable {X Y : VirtualDatum C P v r}
variable (e : Rationalization.of X.abelian ≅ Rationalization.of Y.abelian)
theorem polarizationRatio_comp :
    comp0 _ _ _ (X.polarizationRatio Y e).hom X.polarization =
      X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization := by
  let i := X.dualWitness.rationalPolarizationIso P X.isPolarization
  have hi : comp0 _ _ _ i.inv X.polarization = id0 _ := i.inv_hom_id
  change comp0 _ _ _ (comp0 _ _ _ (X.dualWitness.rationalPullback P Y.dualWitness e.hom
    Y.polarization) i.inv) X.polarization = _
  rw [comp0_assoc, hi, comp0_id0]

private theorem pullback_frobenius (he : X.Intertwines Y e.hom) (hm : X.multiplier = Y.multiplier) :
    X.dualWitness.rationalPullback P X.dualWitness X.frobeniusIso.hom
      (X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization) =
    (X.multiplier : ℚ) • (X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization) := by
  rw [← DualWitness.rationalPullback_comp, he.1, DualWitness.rationalPullback_comp,
    Y.polarized, DualWitness.rationalPullback_smul, hm]

private theorem cancel_polarization {f g : Hom0 X.abelian X.abelian}
    (h : comp0 _ _ _ f X.polarization = comp0 _ _ _ g X.polarization) : f = g :=
  congrArg CategoryTheory.End.asHom (X.changeForm_injective
    (a₁ := CategoryTheory.End.of f) (a₂ := CategoryTheory.End.of g) h)

private theorem ratio_action (he : X.Intertwines Y e.hom) (a : A) :
    comp0 _ _ _ (X.action a).asHom (X.polarizationRatio Y e).hom =
      comp0 _ _ _ (X.polarizationRatio Y e).hom (X.action a).asHom := by
  let a' := (D.harrisHodgePELAlgebra C).involution a
  apply cancel_polarization (X := X)
  conv_rhs => rw [comp0_assoc, X.rosati a, ← comp0_assoc, polarizationRatio_comp]
  conv_lhs => rw [comp0_assoc, polarizationRatio_comp]
  exact X.dualWitness.rationalPullback_adjoint P Y.dualWitness e.hom Y.polarization
    (X.action a) (X.action a') (Y.action a) (Y.action a') (he.2 a) (he.2 a') (Y.rosati a)

/-- With equal multipliers and an equivariant identification, the ratio
commutes both with the algebra action and with Frobenius. -/
theorem polarizationRatio_intertwines (he : X.Intertwines Y e.hom)
    (hm : X.multiplier = Y.multiplier) : X.Intertwines X (X.polarizationRatio Y e).hom := by
  let z := (X.polarizationRatio Y e).hom
  let π := X.frobeniusIso.hom
  let W := X.dualWitness
  let ν := W.rationalPullback P Y.dualWitness e.hom Y.polarization
  have hz : comp0 _ _ _ z X.polarization = ν := polarizationRatio_comp e
  constructor
  · apply cancel_polarization (X := X)
    let i := W.rationalMapIso P W X.frobeniusIso
    apply (cancel_mono i.hom).mp
    change comp0 _ _ _ (comp0 _ _ _ (comp0 _ _ _ π z) X.polarization) (W.rationalMap P W π) =
      comp0 _ _ _ (comp0 _ _ _ (comp0 _ _ _ z π) X.polarization) (W.rationalMap P W π)
    rw [comp0_assoc π, hz, comp0_assoc z, comp0_assoc z]
    change W.rationalPullback P W π ν = comp0 _ _ _ z (W.rationalPullback P W π X.polarization)
    rw [show W.rationalPullback P W π ν = (X.multiplier : ℚ) • ν from pullback_frobenius e he hm,
      show W.rationalPullback P W π X.polarization = (X.multiplier : ℚ) • X.polarization from X.polarized,
      map_smul, hz]
  · exact ratio_action e he

end VirtualDatum

namespace VirtualReference

variable (Z : VirtualReference C P v r hAway γ) {Y : VirtualDatum C P v r}
    (e : Rationalization.of Z.X.abelian ≅ Rationalization.of Y.abelian)

/-- The coefficient in the commutant is determined by the identification. -/
theorem existsUnique_ratio (he : Z.X.Intertwines Y e.hom) (hm : Z.X.multiplier = Y.multiplier) :
    ∃! b : (S)ˣ, Z.X.changeForm (Z.ρ b.val) =
      Z.X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization := by
  obtain ⟨b, hb⟩ := Z.exists_unit_of_intertwines (Z.X.polarizationRatio Y e)
    (VirtualDatum.polarizationRatio_intertwines e he hm)
  have hf : Z.X.changeForm (Z.ρ b.val) =
      Z.X.dualWitness.rationalPullback P Y.dualWitness e.hom Y.polarization := by
    unfold VirtualDatum.changeForm
    rw [hb, VirtualDatum.polarizationRatio_comp]
  exact ⟨b, hf, fun a ha => Units.ext (Z.faithful (Z.X.changeForm_injective (ha.trans hf.symm)))⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

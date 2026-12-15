import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMIsogeny
import Langlands.AbelianScheme.PolarizedFiniteLevel.CMActionComparison
import Langlands.AbelianVariety.FiniteField.FrobeniusWeilProof

/-! # The translated form on the geometric CM fibre -/
open CategoryTheory AlgebraicGeometry IsLocalRing NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Global Langlands.Global.AdelicFunctoriality Langlands.PrimeLocalIntegers
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 3000000
set_option synthInstance.maxHeartbeats 150000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.KottwitzPointCount

open CentralSimpleUnitaryData
open scoped TensorProduct
open KottwitzLocal

namespace VirtualReference

variable
    {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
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
    (Z : VirtualReference C P v r hAway γ)
local notation "F" => D.similitudeSubfield γ
variable (hD : D.IsDivision)
variable (I : RationalIdempotentImage (Z.diagonalEnd hD))
local notation "κ" => LocalResidueClosure v.1
local notation "g" => (⟨(D.rationalInvolution.underlyingUnit γ : A),
  Algebra.self_mem_adjoin_singleton _ _⟩ : F)

open private VirtualReference.commutes from Langlands.Shimura.PEL.HarrisKottwitzVirtualWittReference

namespace DiagonalIsogeny
variable {Z hD I} {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
  {α : (D.similitudeSubfield γ) →+* End0 B}
  (e : Z.DiagonalIsogeny hD I B α) (a : A)

/-- The diagonal inclusion after the isogeny, translated by the left action. -/
def translated : Hom0 B Z.X.abelian :=
  comp0 _ _ _ e.iso.hom (comp0 _ _ _ I.j (Z.X.action a).asHom)

theorem translated_equivariant (x : F) :
    comp0 _ _ _ (α x).asHom (e.translated a) = comp0 _ _ _ (e.translated a) (Z.ρ x).asHom := by
  have hi : comp0 _ _ _ (Z.diagonalAction hD I x).asHom I.j = comp0 _ _ _ I.j (Z.ρ x).asHom :=
    I.restrictAction_inclusion Z.ρ (Z.diagonalEnd_commute hD) x
  have h : comp0 _ _ _ (Z.ρ x).asHom (Z.X.action a).asHom =
      comp0 _ _ _ (Z.X.action a).asHom (Z.ρ x).asHom :=
    congrArg CategoryTheory.End.asHom (VirtualReference.commutes Z x a).eq.symm
  unfold translated
  rw [← comp0_assoc, e.equivariant, comp0_assoc, ← comp0_assoc (Z.diagonalAction hD I x).asHom,
    hi, comp0_assoc I.j, h, comp0_assoc e.iso.hom, comp0_assoc I.j]

theorem translated_adjoint (W : DualWitness B) (x : F) :
    comp0 _ _ _ (α x).asHom (W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization) =
      comp0 _ _ _ (W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization)
        (W.rationalMap P W (α (D.similitudeSubfieldInvolution γ hD x)).asHom) :=
  W.rationalPullback_adjoint P Z.X.dualWitness _ _ _ _ _ _ (e.translated_equivariant a x)
    (e.translated_equivariant a _) (Z.adjoint _ _ rfl)

end DiagonalIsogeny

variable (θ : ℂ ≃+* PadicAlgCl p) (hell : IsElliptic D γ)

include hell in
/-- For any starting rational polarization on the CM fibre, the translated
reference form is obtained by multiplying its CM average by a field element. -/
theorem exists_translated_cmFactor :
    letI := D.finite
    letI := D.similitudeSubfieldField γ hD
    letI := D.similitudeSubfieldBaseAlgebra γ
    letI : NumberField (F) := NumberField.of_module_finite K _
    letI := virtualFieldCM D C hD γ hell
    ∀ (T : VirtualCMModel θ r g) [Algebra (ResidueField T.trait.R) κ]
      (e : Z.DiagonalIsogeny hD I (T.geometric κ) (T.geometricAction κ)) (a : A)
      (W : DualWitness (T.geometric κ)) (lam : Hom0 _ (W.dual P)),
      W.IsRationalPolarization P lam → ∀ H : CMTraceBasis (F), ∃ c : F,
      W.rationalPullback P Z.X.dualWitness (e.translated a) Z.X.polarization =
        comp0 _ _ _ (T.geometricAction κ c).asHom (W.cmAverage P (T.geometricAction κ) lam H) := by
  let := D.finite
  let := D.similitudeSubfieldField γ hD
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (F) := NumberField.of_module_finite K _
  let := virtualFieldCM D C hD γ hell
  intro T _ e a W lam hlam H
  let : IsAlgClosed κ := (placeClosedResidue_isAlgClosure v.1).1
  obtain ⟨ℓ, _, hℓ⟩ := Langlands.AbelianVariety.FrobeniusWeil.exists_prime_ne_zero κ
  refine W.exists_cmAverage_factor P ℓ hℓ (T.geometricAction κ) (T.geometric_dimension κ)
    T.Φ.two_mul_card.symm H hlam _ ?_
  intro x
  let τ : (F) →+* ℂ := Classical.choice inferInstance
  have hx : IsCMField.complexConj (F) x = D.similitudeSubfieldInvolution γ hD x := by
    apply τ.injective
    rw [IsCMField.complexEmbedding_complexConj, virtualReferenceConjugation D C hD γ hell τ x]
  rw [hx]
  exact e.translated_adjoint a W x

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

import Langlands.AbelianScheme.RationalTateBimoduleFrame
import Langlands.AbelianScheme.RationalTateProjectedIntertwiner
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalTate
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittReference
import Batteries.Tactic.OpenPrivate

/-! # Equivariant diagonal isogenies from the Tate range condition -/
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

open Tate.PrimeAdic Langlands.AbelianVariety
open private VirtualReference.commutes VirtualReference.centralizer_commutes from
  Langlands.Shimura.PEL.HarrisKottwitzVirtualWittReference

local notation "κ" => LocalResidueClosure v.1
local notation "pt" => Over.mk (𝟙 (Spec (.of κ)))
variable (B : AbelianScheme (Spec (CommRingCat.of (LocalResidueClosure v.1))))
variable (α : (D.similitudeSubfield γ) →+* End0 B)

/-- An isomorphism up to isogeny respecting the field on the diagonal summand. -/
structure DiagonalIsogeny where
  iso : Rationalization.of B ≅ Rationalization.of I.image
  equivariant : ∀ b, comp0 _ _ _ (α b).asHom iso.hom =
    comp0 _ _ _ iso.hom (Z.diagonalAction hD I b).asHom

private theorem project_equivariant (b : F) :
    comp0 _ _ _ (Z.ρ b).asHom I.projection =
    comp0 _ _ _ I.projection (Z.diagonalAction hD I b).asHom := by
  have hc : comp0 _ _ _ (Z.ρ b).asHom (Z.diagonalEnd hD).asHom =
      comp0 _ _ _ (Z.diagonalEnd hD).asHom (Z.ρ b).asHom :=
    congrArg CategoryTheory.End.asHom (Z.diagonalEnd_commute hD b).eq
  change _ = comp0 _ _ _ I.projection (comp0 _ _ _
    (comp0 _ _ _ (homToHom0 I.inclusion) (Z.ρ b).asHom) I.projection)
  rw [← comp0_assoc, ← comp0_assoc, I.fac, ← hc, comp0_assoc, ← I.fac,
    comp0_assoc I.projection, I.retract, comp0_id0]

variable (ℓ : ℕ) [Fact ℓ.Prime]
local notation "tm" => rationalHomMap (pt) ℓ
local notation "ta" => rationalEndAction (pt) ℓ
local notation "incl" => VirtualForms.inclusion D γ ℚ_[ℓ]

def TateRange {k : Type} [Field k] (m : ℕ) [Fact m.Prime]
    {U V : AbelianScheme (Spec (.of k))} (x : End0 U) (y : End0 V) : Prop :=
  let t := Over.mk (𝟙 (Spec (.of k)))
  linearIntertwiners (rationalEndAction t m U x) (rationalEndAction t m V y) ≤
    (extendRationalTateHomMapAt U V m t).range

set_option maxHeartbeats 1500000
theorem nonempty_diagonalIsogeny (hreg : IsRegularRational D γ)
    {d : ℕ} (hB : B.HasRelativeDimension d) (hd : Module.finrank ℚ (F) = 2 * d)
    (hℓ : (ℓ : κ) ≠ 0) (a : F)
    (hrange : TateRange ℓ (α a) (Z.ρ a)) :
    Nonempty (Z.DiagonalIsogeny hD I B α) := by
  let hc := placeClosedResidue_isAlgClosure v.1
  let : IsAlgClosed (LocalResidueClosure v.1) := hc.1
  let := D.finite
  let := D.simple
  let := D.central
  let := D.similitudeSubfieldField γ hD
  let : Module.Finite ℚ A := Module.Finite.trans (A := K) (M := A)
  let : Module.Finite ℚ (F) := Module.Finite.of_injective
    (F).val.toRingHom.toRatAlgHom.toLinearMap (fun _ _ h => Subtype.ext h)
  let := (RationalTateBimoduleFrame.rank B ℓ hB hℓ).1
  obtain ⟨β⟩ := RationalTateBimoduleFrame.field B ℓ α hB hd hℓ
  obtain ⟨η⟩ := RationalTateBimoduleFrame.nonempty Z.X.abelian ℓ (F).val
    Z.X.action.toRingHom Z.ρ (VirtualReference.commutes Z) Z.centre (VirtualReference.centralizer_commutes hD hreg ℚ_[ℓ])
    Z.X.dimension (HarrisTaylor.harris_algebra_finrank D) hℓ
  have hj (x) : tm I.j (tm I.projection x) = ta Z.X.abelian (Z.diagonalEnd hD) x := by
    have he := LinearMap.congr_fun (rationalHomMap_comp (pt) ℓ I.projection I.j) x
    change tm (comp0 _ _ _ I.projection (homToHom0 I.inclusion)) x = _ at he
    rw [I.fac] at he
    exact he.symm
  have hq (y) : tm I.projection (tm I.j y) = y := by
    have he := LinearMap.congr_fun (rationalHomMap_comp (pt) ℓ I.j I.projection) y
    change tm (comp0 _ _ _ (homToHom0 I.inclusion) I.projection) y = _ at he
    rw [I.retract] at he
    exact he.symm.trans (LinearMap.congr_fun (rationalHomMap_identity (pt) ℓ) y)
  obtain ⟨ξ, hξ⟩ := Z.diagonalFrame hD hreg (ta Z.X.abelian).toRingHom η.frame η.left η.right
    (tm I.projection) (tm I.j) hj hq
  let g := η.frame.toLinearMap.comp ((incl).toLinearMap.comp β.frame.symm.toLinearMap)
  have hg (b) : g ∈ linearIntertwiners (ta B (α b)) (ta Z.X.abelian (Z.ρ b)) := by
    apply mem_linearIntertwiners_iff.mpr
    intro x
    obtain ⟨z, rfl⟩ := β.frame.surjective x
    change η.frame (incl (β.frame.symm (ta B (α b) (β.frame z)))) =
      ta Z.X.abelian (Z.ρ b) (η.frame (incl (β.frame.symm (β.frame z))))
    rw [β.right, η.right, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply,
      map_mul (incl), VirtualForms.inclusion_tmul]
    rfl
  have hb : Function.Bijective ((tm I.projection).comp g) := by
    have he : (tm I.projection).comp g = (β.frame.symm.trans ξ).toLinearMap := by
      apply LinearMap.ext
      intro x
      change tm I.projection (η.frame (incl (β.frame.symm x))) = ξ (β.frame.symm x)
      rw [← hξ, hq]
    rw [he]
    exact (β.frame.symm.trans ξ).bijective
  let := D.similitudeSubfieldBaseAlgebra γ
  let : NumberField (F) := NumberField.of_module_finite K _
  obtain ⟨e, he⟩ := RationalTateIsomorphism.exists_intertwiner (pt) ℓ α Z.ρ
    (Z.diagonalAction hD I) I.projection (Z.project_equivariant hD I)
    (extendRationalTateHomMapAt_injective_at_identity B _ ℓ hℓ) a hrange g hg hb
  exact ⟨e.toIso ℓ hℓ, he⟩

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

import Langlands.AbelianScheme.RationalIdempotentImage
import Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonal
import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayTransportTate

/-! # The away Tate module of the diagonal summand -/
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

/-- The field action on the abelian subvariety cut out by the diagonal. -/
def diagonalAction : F →+* End0 I.image :=
  I.restrictAction Z.ρ (Z.diagonalEnd_commute hD)

section Linear

variable {H : Type} [CommRing H] [Algebra ℚ H]
local notation "ι" => VirtualForms.inclusion D γ H

omit [IsScalarTower E K A] in
theorem diagonal_injective : Function.Injective (ι) := by
  let f := (RingHom.toRatAlgHom (F).val.toRingHom).toLinearMap
  have h : (ι).toLinearMap.restrictScalars ℚ = f.lTensor H := by
    apply TensorProduct.ext'
    intro a b
    rfl
  have hi : Function.Injective f := fun _ _ he => Subtype.ext he
  exact show Function.Injective ((ι).toLinearMap.restrictScalars ℚ) from by
    rw [h]; exact Module.Flat.lTensor_preserves_injective_linearMap _ hi

/-- Restrict a bimodule frame to any linear splitting of the projector. -/
theorem diagonalFrame {V W : Type*} [AddCommGroup V] [Module H V]
    [AddCommGroup W] [Module H W] (hreg : IsRegularRational D γ)
    (f : End0 Z.X.abelian →+* Module.End H V)
    (η : (H ⊗[ℚ] A) ≃ₗ[H] V)
    (ha : ∀ a x, f (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x))
    (hb : ∀ b : F, ∀ x, f (Z.ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A))))
    (q : V →ₗ[H] W) (j : W →ₗ[H] V) (hj : ∀ x, j (q x) = f (Z.diagonalEnd hD) x)
    (hq : ∀ y, q (j y) = y) :
    ∃ ξ : (H ⊗[ℚ] F) ≃ₗ[H] W, ∀ y, j (ξ y) = η (ι y) := by
  let l := q.comp (η.toLinearMap.comp (ι).toLinearMap)
  have he (y) : j (l y) = η (ι y) := (hj _).trans
    ((Z.diagonalEnd_frame hD hreg f η ha hb _).mpr ⟨y, rfl⟩)
  have hi : Function.Injective l := by
    intro x y hxy
    exact diagonal_injective (η.injective (by rw [← he, ← he, hxy]))
  have hs : Function.Surjective l := by
    intro w
    obtain ⟨x, hx⟩ := η.surjective (j w)
    obtain ⟨y, rfl⟩ := (Z.diagonalEnd_frame hD hreg f η ha hb x).mp (by
      rw [hx, ← hj, hq])
    exact ⟨y, show q (η (ι y)) = w by rw [hx, hq]⟩
  exact ⟨LinearEquiv.ofBijective l ⟨hi, hs⟩, he⟩

end Linear

open VirtualAway HarrisKottwitzPrimeLocalTuple.IntegralRepresentation
local notation "pt" => Over.mk (traitAwayPoint v).hom
local notation "Af" => PrimeToFiniteAdeles p
local notation "mt" B:max => GroupScheme.Tate.primeToFiniteAdeleModule (B).toGrp pt hAway
local notation "vt" B:max => Tate.RationalAway (B) pt p
local notation "act" => endAction pt hAway Z.X.abelian
local notation "incl" => VirtualForms.inclusion D γ Af
local notation "tm" => Tate.primeToFiniteAdeleHomMap pt hAway

/-- The diagonal abelian variety has the away realization of a single copy of the
field, compatibly with the original frame and the restricted field action. -/
theorem diagonalTate (hreg : IsRegularRational D γ) :
    letI := mt Z.X.abelian
    letI := mt I.image
    ∀ η : (Af ⊗[ℚ] A) ≃ₗ[Af] vt Z.X.abelian,
    (∀ a x, act (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x)) →
    (∀ b : F, ∀ x, act (Z.ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A)))) →
    ∃ ξ : (Af ⊗[ℚ] F) ≃ₗ[Af] vt I.image,
      (∀ y, tm I.j (ξ y) = η (incl y)) ∧
      ∀ b : F, ∀ y, tm (Z.diagonalAction hD I b).asHom (ξ y) = ξ (y * (1 ⊗ₜ[ℚ] b)) := by
  let := mt Z.X.abelian
  let := mt I.image
  intro η ha hb
  have hj (x) : tm I.j (tm I.projection x) = act (Z.diagonalEnd hD) x := by
    have he := LinearMap.congr_fun (Tate.primeToFiniteAdeleHomMap_comp pt hAway
      I.projection I.j) x
    change tm (comp0 _ _ _ I.projection (homToHom0 I.inclusion)) x = _ at he
    rw [I.fac] at he
    exact he.symm
  have hq (y) : tm I.projection (tm I.j y) = y := by
    have he := LinearMap.congr_fun (Tate.primeToFiniteAdeleHomMap_comp pt hAway
      I.j I.projection) y
    change tm (comp0 _ _ _ (homToHom0 I.inclusion) I.projection) y = _ at he
    rw [I.retract] at he
    exact he.symm.trans (LinearMap.congr_fun (Tate.primeToFiniteAdeleHomMap_identity pt hAway) y)
  obtain ⟨ξ, hξ⟩ := Z.diagonalFrame hD hreg (act).toRingHom η ha hb
    (tm I.projection) (tm I.j) hj hq
  refine ⟨ξ, hξ, fun b y => Function.LeftInverse.injective (g := tm I.projection)
    (f := tm I.j) hq ?_⟩
  have he := I.restrictAction_inclusion Z.ρ (Z.diagonalEnd_commute hD) b
  have hw : tm I.j (tm (Z.diagonalAction hD I b).asHom (ξ y)) = act (Z.ρ b) (tm I.j (ξ y)) := by
    exact (LinearMap.congr_fun (Tate.primeToFiniteAdeleHomMap_comp pt hAway
      (Z.diagonalAction hD I b).asHom I.j) (ξ y)).symm.trans
      ((congrArg (fun u => tm u (ξ y)) he).trans (LinearMap.congr_fun
        (Tate.primeToFiniteAdeleHomMap_comp pt hAway I.j (Z.ρ b).asHom) (ξ y)))
  rw [hw, hξ, hξ, hb, map_mul (incl), VirtualForms.inclusion_tmul]

end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

import Langlands.Algebra.SeparableDiagonalProjection
import Langlands.Shimura.PEL.HarrisKottwitzVirtualWittReference

/-! # The diagonal summand of a regular virtual reference -/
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

open Langlands.CentralSimple VirtualWitt
open private VirtualForms.centralizerEquiv from Langlands.Shimura.PEL.HarrisKottwitzVirtualFormCentralizer

local notation "F" => D.similitudeSubfield γ
local notation "g" => ((D.rationalInvolution.underlyingUnit γ) : A)

variable (hD : D.IsDivision)

/-- The two actions of the commutant field, through the reference and the PEL algebra. -/
def doubleAction :
    letI := D.similitudeSubfieldField γ hD
    F ⊗[K] F →+* End0 Z.X.abelian := by
  letI := D.similitudeSubfieldField γ hD
  exact (Z.jointEnd hD).toRingHom.comp
    (Algebra.TensorProduct.map (AlgHom.id K F) (F).val).toRingHom

/-- The rational projector cutting out the agreement of the two field actions. -/
def diagonalEnd : End0 Z.X.abelian := by
  letI := D.similitudeSubfieldField γ hD
  let := D.finite
  exact Z.doubleAction hD (diagonalProjector K F)

theorem diagonalEnd_idempotent : IsIdempotentElem (Z.diagonalEnd hD) := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  exact diagonalProjector_idempotent.map (Z.doubleAction hD)

private theorem double_left (a : F) :
    letI := D.similitudeSubfieldField γ hD
    Z.doubleAction hD (a ⊗ₜ[K] (1 : F)) = Z.ρ a := by
  change Z.ρ a * Z.X.action 1 = _
  rw [map_one, mul_one]

private theorem double_right (a : F) :
    letI := D.similitudeSubfieldField γ hD
    Z.doubleAction hD ((1 : F) ⊗ₜ[K] a) = Z.X.action (a : A) := by
  change Z.ρ 1 * Z.X.action (a : A) = _
  rw [map_one, one_mul]

theorem diagonalEnd_commute (a : F) : Commute (Z.diagonalEnd hD) (Z.ρ a) := by
  let := D.similitudeSubfieldField γ hD
  rw [← Z.double_left hD a]
  exact (Commute.all _ _).map (Z.doubleAction hD)

theorem diagonalEnd_frobenius : Commute (Z.diagonalEnd hD) Z.X.frobenius := by
  rw [← Z.generator]
  exact Z.diagonalEnd_commute hD _

theorem diagonalEnd_fixed_iff {R V : Type*} [CommRing R] [AddCommGroup V] [Module R V]
    (f : End0 Z.X.abelian →+* Module.End R V) (x : V) :
    f (Z.diagonalEnd hD) x = x ↔ ∀ b : F, f (Z.ρ b) x = f (Z.X.action (b : A)) x := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  refine (diagonalProjector_fixed_iff (f.comp (Z.doubleAction hD)) x).trans ?_
  simp only [RingHom.comp_apply, double_left, double_right]

section Frame
variable {H : Type} [CommRing H] [Algebra ℚ H]
local notation "j" => VirtualForms.inclusion D γ H

omit [IsScalarTower E K A] in
include hD in
private theorem in_field (hreg : IsRegularRational D γ) (x : H ⊗[ℚ] A) :
    (∀ b : F, Commute x (1 ⊗ₜ[ℚ] (b : A))) ↔ ∃ y, j y = x := by
  let := D.similitudeSubfieldField γ hD
  let T := Subalgebra.centralizer H {((1 : H) ⊗ₜ[ℚ] g)}
  let e : (H ⊗[ℚ] F) ≃ₐ[H] T :=
    (Algebra.TensorProduct.congr (AlgEquiv.refl : H ≃ₐ[H] H)
      (VirtualForms.centralizerEquiv D γ hD hreg)).trans (baseChangeElementCentralizer H g)
  have he (z : H ⊗[ℚ] F) : j z = (e z).val := by
    induction z using TensorProduct.inductionOn with
    | tmul r y => rfl
    | add z z' hz hz' => rw [map_add, map_add, hz, hz']; rfl
  constructor
  · intro hx
    have hm : x ∈ T := by
      apply (Subalgebra.mem_centralizer_iff H).mpr
      intro a ha
      rw [Set.mem_singleton_iff.mp ha]
      exact (hx ⟨g, Algebra.self_mem_adjoin_singleton _ _⟩).symm.eq
    exact ⟨e.symm ⟨x, hm⟩, by rw [he, e.apply_symm_apply]⟩
  · rintro ⟨y, rfl⟩ b
    rw [← VirtualForms.inclusion_tmul]
    exact (Commute.all _ _).map (j)

/-- The projected subspace in any bimodule frame is the scalar extension
of the rational commutant field inside the algebra. -/
theorem diagonalEnd_frame {V : Type*} [AddCommGroup V] [Module H V]
    (hreg : IsRegularRational D γ) (f : End0 Z.X.abelian →+* Module.End H V)
    (η : (H ⊗[ℚ] A) ≃ₗ[H] V)
    (ha : ∀ a x, f (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x))
    (hb : ∀ b : F, ∀ x, f (Z.ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A)))) (x : H ⊗[ℚ] A) :
    f (Z.diagonalEnd hD) (η x) = η x ↔ ∃ y, j y = x := by
  rw [diagonalEnd_fixed_iff, ← in_field hD hreg]
  simp only [ha, hb, η.injective.eq_iff]
  rfl

end Frame
end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

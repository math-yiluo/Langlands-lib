import Langlands.Shimura.PEL.HarrisKottwitzVirtualCMForm
/-! # Projection of a returned frame onto the CM summand -/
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

open private VirtualReference.in_field from Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonal
open private VirtualReference.project_equivariant from Langlands.Shimura.PEL.HarrisKottwitzVirtualDiagonalIsogeny

section Frame
variable {H R V : Type} [CommRing H] [Algebra ℚ H] [CommRing R] [AddCommGroup V]
  [Module R V] [Module H V]
local notation "j" => VirtualForms.inclusion D γ H

/-- The diagonal endomorphism preserves the range of an intertwining frame,
even when the frame becomes surjective only after extending scalars. -/
theorem diagonalEnd_range (hreg : IsRegularRational D γ)
    (f : End0 Z.X.abelian →+* Module.End R V) (η : (H ⊗[ℚ] A) →ₗ[H] V)
    (hi : Function.Injective η)
    (ha : ∀ a x, f (Z.X.action a) (η x) = η ((1 ⊗ₜ[ℚ] a) * x))
    (hb : ∀ b : F, ∀ x, f (Z.ρ b) (η x) = η (x * (1 ⊗ₜ[ℚ] (b : A)))) (x : H ⊗[ℚ] A) :
    ∃ y, f (Z.diagonalEnd hD) (η x) = η (j y) := by
  let := D.similitudeSubfieldField γ hD
  have aux (z : F ⊗[K] F) : ∃ a, f (Z.doubleAction hD z) (η x) = η a := by
    induction z using TensorProduct.inductionOn with
    | add y z hy hz =>
      obtain ⟨u, hu⟩ := hy
      obtain ⟨v, hv⟩ := hz
      exact ⟨u + v, by rw [map_add, map_add, LinearMap.add_apply, hu, hv, map_add]⟩
    | tmul y z =>
      change ∃ a, f (Z.ρ y * Z.X.action (z : A)) (η x) = η a
      rw [map_mul, Module.End.mul_apply, ha, hb]
      exact ⟨_, rfl⟩
  let := D.finite
  obtain ⟨a, he⟩ : ∃ a, f (Z.diagonalEnd hD) (η x) = η a :=
    aux (Langlands.CentralSimple.diagonalProjector K (F))
  have hd : f (Z.diagonalEnd hD) (η a) = η a := by
    rw [← he, ← Module.End.mul_apply, ← map_mul, Z.diagonalEnd_idempotent hD]
  obtain ⟨y, hy⟩ := (VirtualReference.in_field (H := H) hD hreg a).mp fun b => hi (by
    rw [← hb, ← ha]; exact (Z.diagonalEnd_fixed_iff hD f _).mp hd b)
  exact ⟨y, by rw [hy, he]⟩

end Frame

namespace DiagonalIsogeny
variable {Z hD I} {B : AbelianScheme (Spec (.of (LocalResidueClosure v.1)))}
  {α : (D.similitudeSubfield γ) →+* End0 B}
  (e : Z.DiagonalIsogeny hD I B α)
local notation "X" => Z.X.abelian

/-- Projection to the diagonal summand followed by the inverse isogeny. -/
def project : Hom0 X B := comp0 _ _ _ I.projection e.iso.inv

/-- Inclusion before translation. -/
def embed : Hom0 B X := comp0 _ _ _ e.iso.hom I.j

theorem project_embed : comp0 _ _ _ e.project e.embed = (Z.diagonalEnd hD).asHom := by
  have h : comp0 _ _ _ e.iso.inv e.iso.hom = id0 I.image := e.iso.inv_hom_id
  unfold project embed
  rw [comp0_assoc, ← comp0_assoc e.iso.inv, h, id0_comp0]
  exact I.fac

theorem embed_project : comp0 _ _ _ e.embed e.project = id0 B := by
  unfold project embed
  rw [comp0_assoc, ← comp0_assoc I.j, I.retract, id0_comp0]
  exact e.iso.hom_inv_id

theorem project_action (b : F) : comp0 _ _ _ (Z.ρ b).asHom e.project =
    comp0 _ _ _ e.project (α b).asHom := by
  have h : comp0 _ _ _ (Z.diagonalAction hD I b).asHom e.iso.inv =
      comp0 _ _ _ e.iso.inv (α b).asHom := by
    have h₁ : comp0 _ _ _ e.iso.inv e.iso.hom = id0 I.image := e.iso.inv_hom_id
    have h₂ : comp0 _ _ _ e.iso.hom e.iso.inv = id0 B := e.iso.hom_inv_id
    rw [← id0_comp0 (comp0 _ _ _ (Z.diagonalAction hD I b).asHom e.iso.inv), ← h₁,
      comp0_assoc, ← comp0_assoc e.iso.hom, ← e.equivariant, comp0_assoc (α b).asHom, h₂,
      comp0_id0]
  unfold project
  rw [← comp0_assoc, VirtualReference.project_equivariant Z hD I, comp0_assoc, h, comp0_assoc]

theorem embed_translate (a : A) : e.translated a = comp0 _ _ _ e.embed (Z.X.action a).asHom :=
  (comp0_assoc e.iso.hom I.j (Z.X.action a).asHom).symm

end DiagonalIsogeny
end VirtualReference
end Langlands.Shimura.PEL.KottwitzPointCount

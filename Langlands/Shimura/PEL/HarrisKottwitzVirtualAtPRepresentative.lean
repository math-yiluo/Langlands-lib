import Langlands.Shimura.PEL.HarrisKottwitzVirtualAwayLocalSquare
import Langlands.Shimura.PEL.HarrisKottwitzVirtualLocalizationField
import Langlands.Shimura.PEL.HarrisKottwitzVirtualChangeCommutant
import Langlands.Shimura.PEL.HarrisKottwitzGenericFibre

/-! # A rational representative for the comparison at the prime -/
noncomputable section

open NumberField Langlands.CentralSimple Langlands.GroupScheme.SU3Root
open scoped TensorProduct

set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1400000

namespace Langlands.Shimura.PEL.KottwitzPointCount.VirtualChange
open Langlands.Global CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple
variable {p : ℕ} [Fact p.Prime]

private local instance (priority := high) (v : Langlands.Global.FinitePlace ℚ) :
    Algebra ℚ (FiniteCompletion ℚ v) :=
  IsDedekindDomain.HeightOneSpectrum.instAlgebraAdicCompletion (𝓞 ℚ) ℚ v

/-- Weak approximation in the number field gives a representative up to
an inverse square in its tensor product with the p-adics. -/
theorem padic_square {T : Type} [Field T] [NumberField T] (a : (ℚ_[p] ⊗[ℚ] T)ˣ) :
    ∃ (b : Tˣ) (z : (ℚ_[p] ⊗[ℚ] T)ˣ), a.val = (1 ⊗ₜ[ℚ] b.val) * z.val * z.val := by
  let e : FiniteCompletion ℚ (rationalPrimePlace p) ≃ₐ[ℚ] ℚ_[p] :=
    (rationalPlaceCompletionEquiv p).toAlgEquiv.toRingEquiv.toRatAlgEquiv
  let f := Algebra.TensorProduct.congr e (AlgEquiv.refl : T ≃ₐ[ℚ] T)
  obtain ⟨b, z, hz⟩ := VirtualAway.exists_local_square (rationalPrimePlace p)
    (Units.map f.symm.toMonoidHom a)
  let u := Units.map f.toMonoidHom z
  have he : (1 ⊗ₜ[ℚ] b.val) = a.val * u.val * u.val := by
    change _ = f.symm a.val * z.val * z.val at hz
    have h := congrArg f hz
    rw [map_mul, map_mul, AlgEquiv.apply_symm_apply] at h
    change e 1 ⊗ₜ[ℚ] b.val = a.val * u.val * u.val at h
    rw [map_one] at h
    exact h
  refine ⟨b, u⁻¹, ?_⟩
  change a.val = (1 ⊗ₜ[ℚ] b.val) * u.inv * u.inv
  rw [he, mul_assoc (a.val * u.val), u.val_inv, mul_one,
    mul_assoc, u.val_inv, mul_one]

private theorem represent_fixed {T S : Type} [Field T] [Field S] [NumberField T] [NumberField S]
    [Algebra T S] [alg : Algebra ℚ S] (c : S →ₐ[ℚ] S) (hi : Function.Involutive c)
    (ht : ∀ a, c a = a ↔ ∃ x : T, algebraMap T S x = a)
    (a : (ℚ_[p] ⊗[ℚ] S)ˣ) (ha : Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) c a.val = a.val) :
    ∃ (b : Tˣ) (z : (ℚ_[p] ⊗[ℚ] S)ˣ), a.val = (1 ⊗ₜ[ℚ] algebraMap T S b.val) *
      Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) c z.val * z.val := by
  have he : alg = DivisionRing.toRatAlgebra := Subsingleton.elim _ _
  subst alg
  obtain ⟨u, hu⟩ := VirtualAway.descend_unit (c) hi ht a ha
  obtain ⟨b, z, hz⟩ := padic_square u
  let j := Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (IsScalarTower.toAlgHom ℚ T S)
  let C := Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (c)
  have hC (x : ℚ_[p] ⊗[ℚ] T) : C (j x) = j x := by
    induction x using TensorProduct.inductionOn with
    | add x y hx hy => rw [map_add, map_add, hx, hy]
    | tmul r y =>
      change r ⊗ₜ[ℚ] c (algebraMap T S y) = r ⊗ₜ[ℚ] algebraMap T S y
      rw [(ht _).mpr ⟨y, rfl⟩]
  refine ⟨b, Units.map j.toMonoidHom z, ?_⟩
  change a.val = j (1 ⊗ₜ[ℚ] b.val) * C (j z.val) * j z.val
  rw [hC, ← map_mul j, ← map_mul j, ← hz]
  exact hu.symm

variable {E K A : Type} [Field E] [NumberField E] [IsTotallyReal E]
  [Field K] [NumberField K] [IsTotallyComplex K]
  [Algebra E K] [Algebra.IsQuadraticExtension E K]
  [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
  [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
  {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
  {γ : D.rationalInvolution.similitudes} (hD : D.IsDivision)

local notation "S" => D.similitudeSubfield γ
local notation "T" => D.similitudeSubfieldFixed γ hD
local notation "σ" => D.similitudeSubfieldInvolution γ hD

private local instance : Algebra E S := D.similitudeSubfieldBaseAlgebra γ
private local instance : IsScalarTower E K S := IsScalarTower.of_algebraMap_eq fun _ => rfl
local notation "c" => conjugation D γ hD

/-- An involution-fixed local unit realized by a rational change and a
local change of coordinates. -/
def RepresentedAtP : Prop :=
  letI := D.similitudeSubfieldField γ hD
  ∀ a : (ℚ_[p] ⊗[ℚ] S)ˣ, Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (c) a.val = a.val →
    ∃ (b : VirtualChange (D := D) γ) (z : (ℚ_[p] ⊗[ℚ] S)ˣ),
      a.val = (1 ⊗ₜ[ℚ] b.val.val) * Algebra.TensorProduct.map (AlgHom.id ℚ_[p] ℚ_[p]) (c) z.val * z.val

theorem representedAtP : RepresentedAtP (p := p) (γ := γ) hD := by
  let := D.similitudeSubfieldField γ hD
  let := D.finite
  let : FiniteDimensional E S := Module.Finite.trans K S
  let : NumberField S := NumberField.of_module_finite K S
  let : NumberField T := NumberField.of_module_finite E T
  let : Algebra ℚ S := (S).algebra'
  have hi : Function.Involutive (c) := (σ).apply_apply
  have ht (a : S) : c a = a ↔ ∃ x : T, algebraMap T S x = a := by
    exact ⟨fun h => ⟨⟨a, (mem_unitaryEmbeddingFixedField σ _).mpr h⟩, rfl⟩,
      by rintro ⟨x, rfl⟩; exact (mem_unitaryEmbeddingFixedField σ _).mp x.property⟩
  intro a ha
  obtain ⟨b, z, hz⟩ := represent_fixed (c) hi ht a ha
  exact ⟨ofFixedUnit hD b, z, hz⟩

end Langlands.Shimura.PEL.KottwitzPointCount.VirtualChange

import Langlands.Stabilization.Ordinary.Local.TorusTruncation
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.ClassFieldTheory.Global.IntegralIdeleCoefficients

/-! # Keeping prescribed norm coordinates and setting outside valuations to zero -/

open CategoryTheory Langlands.Tate Langlands.Global Langlands.Global.IdeleDensity
open Langlands.ClassFieldTheory.Local Langlands.ClassFieldTheory.Global
open Langlands.Global.AdelicFunctoriality Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.Global.Arithmetic.SUnitIdeleTopology
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u v

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField E]

private theorem keep_coordinates (S : Finset (FinitePlace E)) (x : Ideles E) :
    ∃ y ∈ sUnitIdeles E S, infPart (y⁻¹ * x) = 1 ∧ ∀ w ∈ S, coord w (y⁻¹ * x) = 1 := by
  classical
  let a : finiteModel E S := fun w =>
    ⟨if w ∈ S then finiteIdeleProjection E w x else 1, (mem_localFactor_iff E S w _).mpr
      (fun hw => by simp [hw])⟩
  let z : model E S := ((ideleProductEquiv E x).1, a)
  let y := assemble E S z
  refine ⟨y, assemble_mem_sUnitIdeles E S z, ?_, ?_⟩
  · have h : infPart y = infPart x := rfl
    rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]
  · intro w hw
    have h : coord w y = coord w x := by
      have e : finiteIdeleProjection E w y = finiteIdeleProjection E w x := ite_eq_left hw
      exact congrArg Units.val e
    rw [map_mul, ← h, ← map_mul, inv_mul_cancel, map_one]

variable [NumberField F] [Algebra F E] [Fintype (E ≃ₐ[F] E)]
  {V : Finset (FinitePlace F)} {S : Finset (FinitePlace E)}
  (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E))

private theorem valuation_retained (hs : ∀ w ∈ S, w.under (𝓞 F) ∈ V)
    (y : Ideles E) (hy : y ∈ sUnitIdeles E S) (d : D) :
    outsideValues D V (normToInvariants (adelic D) (pure D y d)) = 0 := by
  funext w
  change valuation D w.1 ((adelic D).ρ.norm (pure D y d)) = 0
  rw [Representation.norm, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hw : finitePlaceEquiv σ.toRingEquiv w.1 ∉ S := by
    intro h
    have h' := hs _ h
    rw [IdeleGaloisDescentProof.finitePlaceEquiv_under] at h'
    exact w.2.1 h'
  have hv : ideleExponent w.1 (relativeIdeleAut F E σ y) = 1 := by
    rw [ideleExponent_eq_one_iff, valued_ideleCoordinate_relativeIdeleAut]
    exact (ideleExponent_eq_one_iff _ _).mp (mem_sUnitIdeles_iff.mp hy _ hw)
  have he : exponent (F := F) w.1 (Additive.ofMul (relativeIdeleAut F E σ y)) = 0 := by
    change ULift.up (Multiplicative.toAdd (ideleExponent w.1 (relativeIdeleAut F E σ y))) = _
    rw [hv]
    rfl
  have ht : (adelic D).ρ σ (pure D y d) = pure D (relativeIdeleAut F E σ y) (D.ρ σ d) :=
    TensorProduct.map_tmul ((relativeIdeleRepresentation F E).ρ σ) (D.ρ σ) (Additive.ofMul y) d
  have aux (a : (relativeIdeleRepresentation F E).V) (ha : exponent (F := F) w.1 a = 0) :
      valuation D w.1 (TensorProduct.tmul IntegralScalar.{u}
        (M := (relativeIdeleRepresentation F E).V) (N := D.V) a (D.ρ σ d)) = 0 := by
    rw [valuation, LinearMap.comp_apply, TensorProduct.map_tmul, ha, TensorProduct.zero_tmul,
      map_zero]
  rw [ht]
  exact aux _ he

omit [NumberField F] in
private theorem principal_pure (x : Eˣ) (d : D) :
    principal D (normToInvariants (unitsRepresentation F E ⊗ D)
      (TensorProduct.tmul IntegralScalar.{u} (M := (unitsRepresentation F E).V) (N := D.V)
        (Additive.ofMul x) d)) = normToInvariants (adelic D) (pure D (diagonalUnits E x) d) := by
  let a := TensorProduct.tmul IntegralScalar.{u} (M := (unitsRepresentation F E).V)
    (N := D.V) (Additive.ofMul x) d
  let j := principalIdeleCoefficients F E ⊗ₘ 𝟙 D
  have he : j.hom a = pure D (diagonalUnits E x) d :=
    Representation.IntertwiningMap.tensor_apply (principalIdeleCoefficients F E).hom
      (Rep.Hom.hom (𝟙 D)) (Additive.ofMul x) d
  apply Subtype.ext
  rw [← he]
  exact congrArg (fun k : (unitsRepresentation F E ⊗ D) ⟶ adelic D => k.hom a) (Rep.norm_comm j).symm

end TorusNorm

open TorusNorm in
theorem torusTruncation : TorusTruncationStatement.{u,v} := by
  intro F E _ _ _ _ _ _ _ V S hs D R _ b hb y
  refine TensorProduct.inductionOn (R := IntegralScalar.{u})
    (M := (unitsRepresentation F E).V) (N := D.V)
    (motive := fun a => ∃ z : (adelic D).V, b (normToInvariants (adelic D) z) =
      b (principal D (normToInvariants (unitsRepresentation F E ⊗ D) a)) ∧
      outsideValues D V (normToInvariants (adelic D) z) = 0) y ?_ ?_
  · intro a d
    let x := diagonalUnits E (@Additive.toMul Eˣ a)
    obtain ⟨z, hz, hi, hc⟩ := keep_coordinates S x
    refine ⟨TorusNorm.pure D z d, ?_, valuation_retained D hs z hz d⟩
    have h := hb _ hi hc d
    have he : TorusNorm.pure D (z⁻¹ * x) d = TorusNorm.pure D x d - TorusNorm.pure D z d := by
      rw [mul_comm, ← div_eq_mul_inv]
      exact TensorProduct.sub_tmul (R := IntegralScalar.{u}) (M := (relativeIdeleRepresentation F E).V)
        (N := D.V) (Additive.ofMul x) (Additive.ofMul z) d
    rw [he, map_sub, map_sub] at h
    exact (sub_eq_zero.mp h).symm.trans (congrArg b (principal_pure D (@Additive.toMul Eˣ a) d).symm)
  · rintro a a' ⟨z, hz, he⟩ ⟨z', hz', he'⟩
    refine ⟨z + z', ?_, ?_⟩
    · simp only [map_add, hz, hz']
    · rw [map_add, map_add, he, he', zero_add]

end Langlands.Stabilization.Ordinary.Local

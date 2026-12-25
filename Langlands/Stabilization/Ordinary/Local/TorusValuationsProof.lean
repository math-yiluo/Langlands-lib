import Langlands.Stabilization.Ordinary.Local.TorusValuations
import Langlands.ClassFieldTheory.Global.IdeleGaloisDescentProof
import Langlands.ClassFieldTheory.Global.IntegralIdeleCoefficients

/-! # Local constancy of the full tuple of valuation coordinates -/

open CategoryTheory IsDedekindDomain Langlands.Tate Langlands.Global
open NumberField (IdeleGroup)
open Langlands.ClassFieldTheory.Global Langlands.Global.Arithmetic.IdeleSUnits
open Langlands.Global.AdelicFunctoriality Langlands.Global.Arithmetic.SUnitIdeleTopology
open scoped MonoidalCategory NumberField Langlands.Global.AdelicFunctoriality.FiniteExtension

namespace Langlands.Stabilization.Ordinary.Local

universe u

namespace TorusNorm

variable {F E : Type u} [Field F] [Field E] [NumberField F] [NumberField E] [Algebra F E]
  (D : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (V : Finset (FinitePlace F))

omit [NumberField F] in
private theorem valuation_pure_zero (w : FinitePlace E) (x : Ideles E)
    (h : ideleExponent w x = 1) (d : D) : valuation D w (pure D x d) = 0 := by
  have he : exponent (F := F) w (Additive.ofMul x) = 0 := by
    change ULift.up (Multiplicative.toAdd (ideleExponent w x)) = _
    rw [h]
    rfl
  have aux (a : (relativeIdeleRepresentation F E).V) (ha : exponent (F := F) w a = 0) :
      valuation D w (TensorProduct.tmul IntegralScalar.{u} (M := (relativeIdeleRepresentation F E).V)
        (N := D.V) a d) = 0 := by
    unfold valuation
    rw [LinearMap.comp_apply, TensorProduct.map_tmul, ha, TensorProduct.zero_tmul, map_zero]
  exact aux _ he

variable [Fintype (E ≃ₐ[F] E)]

private theorem norm_outside_zero (x : Ideles E)
    (hx : ∀ w : FinitePlace E, Outside V w → ideleExponent w x = 1) (d : D) :
    outsideValues D V (normToInvariants (adelic D) (pure D x d)) = 0 := by
  funext w
  change valuation D w.1 ((adelic D).ρ.norm (pure D x d)) = 0
  rw [Representation.norm, LinearMap.sum_apply, map_sum]
  refine Finset.sum_eq_zero fun σ _ => ?_
  have hw : Outside V (finitePlaceEquiv σ.toRingEquiv w.1) := by
    unfold Outside
    rw [IdeleGaloisDescentProof.finitePlaceEquiv_under]
    exact w.2
  have hv : ideleExponent w.1 (relativeIdeleAut F E σ x) = 1 := by
    rw [ideleExponent_eq_one_iff, valued_ideleCoordinate_relativeIdeleAut]
    exact (ideleExponent_eq_one_iff _ _).mp (hx _ hw)
  have ht : (adelic D).ρ σ (pure D x d) = pure D (relativeIdeleAut F E σ x) (D.ρ σ d) :=
    TensorProduct.map_tmul ((relativeIdeleRepresentation F E).ρ σ) (D.ρ σ) (Additive.ofMul x) d
  rw [ht]
  exact valuation_pure_zero D w.1 _ hv _

private theorem norm_outside_constant (d : D) : IsLocallyConstant (fun x : Ideles E =>
    outsideValues D V (normToInvariants (adelic D) (pure D x d))) := by
  apply (IsLocallyConstant.iff_exists_open _).mpr
  intro x
  refine ⟨(fun y : Ideles E => y / x) ⁻¹' (sUnitIdeles E ∅ : Set (Ideles E)),
    (isOpen_sUnitIdeles E ∅).preimage (continuous_id.div_const x), ?_, ?_⟩
  · change x / x ∈ sUnitIdeles E ∅
    rw [div_self']
    exact Subgroup.one_mem _
  · intro y hy
    have h := norm_outside_zero D V (y / x)
      (fun w _ => mem_sUnitIdeles_iff.mp hy w (Finset.notMem_empty _)) d
    have hd : pure D (y / x) d = pure D y d - pure D x d :=
      TensorProduct.sub_tmul (R := IntegralScalar.{u}) (M := (relativeIdeleRepresentation F E).V)
        (N := D.V) (Additive.ofMul y) (Additive.ofMul x) d
    rw [hd, map_sub, map_sub] at h
    exact sub_eq_zero.mp h

private theorem away_outside_zero (S : Finset (FinitePlace E)) (x : Ideles E)
    (hx : away V S x) (d : D) :
    outsideValues D V (normToInvariants (adelic D) (pure D x d)) = 0 := by
  refine norm_outside_zero D V x ?_ d
  intro w hw
  rw [ideleExponent_eq_one_iff]
  by_cases hs : w ∈ S
  · have he : ideleCoordinate w x = 1 := Units.ext (hx.2.1 _ hs)
    rw [he, Units.val_one, map_one]
  · exact HeightOneSpectrum.adicCompletionIntegers.mem_units_iff_valued_eq_one.mp
      (hx.2.2 w hs hw.1 hw.2)

set_option maxHeartbeats 600000 in
omit [Fintype (E ≃ₐ[F] E)] in
private theorem insert_outside_zero [IsGalois F E]
    (M : Rep.{u} IntegralScalar.{u} (E ≃ₐ[F] E)) (P : FullPlace M) (hp : P.v ∈ V)
    (y : (M ⊗ D).ρ.invariants) : outsideValues D V (insertTensor D P.inclusion y) = 0 := by
  funext w
  have hne : w.1 ≠ P.w.1 := by
    intro he
    exact w.2.1 (by rw [he, finitePlacesAbove_under P.v P.w]; exact hp)
  let i := P.inclusion ⊗ₘ 𝟙 D
  change valuation D w.1 (i.hom y.val) = 0
  refine TensorProduct.inductionOn (R := IntegralScalar.{u}) (M := M.V) (N := D.V)
    (motive := fun z => valuation D w.1 (i.hom z) = 0) y.val ?_ ?_
  · intro a d
    let u := @Additive.toMul (P.w.1.adicCompletion E)ˣ (P.q.hom.hom a)
    let x := IdeleGroup.ofAdicCompletion (𝓞 E) E P.w.1 u
    have he : ideleExponent w.1 x = 1 := by
      unfold ideleExponent x
      rw [MonoidHom.comp_apply, ideleCoordinate_ofAdicCompletion_of_ne hne, map_one]
    have hi : i.hom (TensorProduct.tmul IntegralScalar.{u} (M := M.V) (N := D.V) a d) =
        pure D x d := Representation.IntertwiningMap.tensor_apply P.inclusion.hom
          (Rep.Hom.hom (𝟙 D)) a d
    rw [hi]
    exact valuation_pure_zero D w.1 x he d
  · intro a b ha hb
    rw [map_add, map_add, ha, hb, zero_add]

end TorusNorm

open TorusNorm in
/-- All selected valuations are fixed on cosets of the integral idèles. -/
theorem torusValuations : TorusValuationsStatement.{u} := by
  intro F E _ _ _ _ _ _ _ V D
  exact ⟨norm_outside_constant D V, away_outside_zero D V, insert_outside_zero D V⟩

end Langlands.Stabilization.Ordinary.Local

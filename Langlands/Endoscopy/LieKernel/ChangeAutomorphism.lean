import Langlands.Endoscopy.LieKernel.Change
import Langlands.Representation.Whittaker.PadicCharacterIndependence
import Langlands.LocalField.CharZeroPadicRealization

/-! # The automorphism relating two Fourier pairings -/

noncomputable section
namespace Langlands.Endoscopy.LieKernel

open _root_.CategoryTheory _root_.AlgebraicGeometry GroupScheme Weighted Weighted.RationalLie
open Langlands.AlgebraicGeometry.PointTopology HarmonicAnalysis
open scoped _root_.CategoryTheory.MonObj GroupScheme.Lie.FieldLie Weighted.RationalLie Instances

universe u v

namespace ChangeAutomorphism

section Separation
variable {F : Type u} [Field F] [TopologicalSpace F] {V : Type v} [AddCommGroup V] [Module F V]

/-- A nontrivial additive character composed with a nondegenerate form
separates the points of the second argument. -/
theorem eq_of_character_pairing (ψ : UnitaryAdditiveCharacter F) {B : LinearMap.BilinForm F V}
    (hB : B.Nondegenerate) {u u' : V}
    (h : ∀ w, ψ.complex (B w u) = ψ.complex (B w u')) : u = u' := by
  by_contra hne
  obtain ⟨w, hw⟩ : ∃ w, B w (u - u') ≠ 0 := by
    by_contra hall
    push Not at hall
    exact sub_ne_zero.mpr hne (hB.2 _ fun w => hall w)
  have hone : ∀ y, ψ (B y (u - u')) = 1 := by
    intro y
    have hy : ψ (B y u) = ψ (B y u') := Circle.coe_injective (h y)
    rw [map_sub, AddChar.map_sub_eq_div, hy, div_self']
  apply ψ.nontrivial
  refine DFunLike.ext _ _ fun t => ?_
  have := hone ((t / B w (u - u')) • w)
  rw [map_smul, LinearMap.smul_apply, smul_eq_mul, div_mul_cancel₀ _ hw] at this
  rw [AddChar.one_apply]
  exact this

end Separation

section Equivariance
variable {F : Type u} [Field F] [TopologicalSpace F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]

/-- Any automorphism relating the two pairings commutes with the rational adjoint action. -/
theorem pairing_change_smul {ψ ψ' : UnitaryAdditiveCharacter F} {P Q : Pairing G}
    {τ : Space G ≃ₗ[F] Space G}
    (hτ : ∀ v w, ψ'.complex (Q.form v w) = ψ.complex (P.form v (τ w)))
    (g : rationalPoints G) (x : Space G) : τ (g • x) = g • τ x := by
  refine eq_of_character_pairing ψ P.nonsingular fun v => ?_
  rw [← hτ, ← smul_inv_smul g v, Q.invariant, hτ, P.invariant]

end Equivariance


variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]

/-- Two Fourier pairings on the Lie algebra differ by a unique linear automorphism
of the second argument. -/
theorem existsUnique_pairing_change (ψ ψ' : UnitaryAdditiveCharacter F) (P Q : Pairing G) :
    ∃! τ : Space G ≃ₗ[F] Space G, ∀ v w,
      ψ'.complex (Q.form v w) = ψ.complex (P.form v (τ w)) := by
  obtain ⟨a, ha⟩ : ∃ a : Fˣ, ψ.scale a = ψ' :=
    (CharZeroLocalField.topologicalData F).exists_unit_scale_eq ψ ψ'
  have hscale : ∀ t, ψ'.complex t = ψ.complex ((a : F) * t) := by
    intro t
    rw [← ha]
    rfl
  let τ : Space G ≃ₗ[F] Space G :=
    (Q.form.toDual Q.nonsingular).trans
      ((LinearEquiv.smulOfUnit a).trans (P.form.toDual P.nonsingular).symm)
  have hτ : ∀ w, P.form.toDual P.nonsingular (τ w) = a • Q.form.toDual Q.nonsingular w := by
    intro w
    simp only [τ, LinearEquiv.trans_apply, LinearEquiv.apply_symm_apply]
    rfl
  have hex : ∀ v w, ψ'.complex (Q.form v w) = ψ.complex (P.form v (τ w)) := by
    intro v w
    have h := LinearMap.congr_fun (hτ w) v
    rw [LinearMap.BilinForm.toDual_def, LinearMap.smul_apply, LinearMap.BilinForm.toDual_def,
      Units.smul_def, smul_eq_mul] at h
    rw [hscale, P.symmetric.eq v, h, Q.symmetric.eq w]
  refine ⟨τ, hex, fun σ hσ => ?_⟩
  exact LinearEquiv.ext fun w => eq_of_character_pairing ψ P.nonsingular fun v => by
    rw [← hσ v w, hex]

end ChangeAutomorphism

end Langlands.Endoscopy.LieKernel

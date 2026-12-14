import Langlands.AbelianVariety.FiniteField.RationalEndomorphismSemisimple
import Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius
import Langlands.Algebra.PadicTensorApproximation
import Batteries.Tactic.OpenPrivate

/-! # Rational intertwiners inducing a Tate isomorphism after projection -/

noncomputable section

open CategoryTheory AlgebraicGeometry Polynomial
open scoped TensorProduct

namespace Langlands.AbelianScheme

open Tate.PrimeAdic AbelianVariety
open private linearIntertwiners_le_aeval from
  Langlands.AbelianVariety.FiniteField.RationalTateVirtualFrobenius

universe u
variable {S : Scheme.{u}} (T : Over S) (ℓ : ℕ) [Fact ℓ.Prime]
    {A B C : AbelianScheme S}

/-- A rational morphism inducing an isomorphism at a specified Tate realization. -/
structure RationalTateIsomorphism (A C : AbelianScheme S) where
  hom : Hom0 A C
  bijective : Function.Bijective (rationalHomMap T ℓ hom)

namespace RationalTateIsomorphism

theorem faithful (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T)) :
    Function.Injective (rationalHomMap T ℓ (A := A) (B := B)) := by
  intro x y h
  apply Module.Flat.tensorProduct_mk_injective (R := ℚ) (S := ℚ_[ℓ]) (M := Hom0 A B)
  apply hinj
  change (1 : ℚ_[ℓ]) • rationalHomMap T ℓ x = (1 : ℚ_[ℓ]) • rationalHomMap T ℓ y
  rw [h]

variable {M : Type*} [Field M] [NumberField M]
  (α : M →+* End0 A) (β : M →+* End0 B)

local notation "tm" => rationalHomMap T ℓ
local notation "ta" => rationalEndAction T ℓ

private theorem generator {b : M} (hb : Algebra.adjoin ℚ {b} = ⊤) (a : M) :
    linearIntertwiners (ta A (α b)) (ta B (β b)) ≤
      linearIntertwiners (ta A (α a)) (ta B (β a)) := by
  have ha : a ∈ Algebra.adjoin ℚ {b} := hb.symm ▸ Algebra.mem_top
  rw [Algebra.adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨P, rfl⟩ := ha
  let u := (ta A).comp α.toRatAlgHom
  let v := (ta B).comp β.toRatAlgHom
  have h := linearIntertwiners_le_aeval (u b) (v b) P
  rw [aeval_algHom_apply u, aeval_algHom_apply v] at h
  exact h

private theorem projected [FiniteDimensional ℚ_[ℓ] (Rational A T ℓ)]
    (x : End0 A) (y : End0 B) (q : Hom0 B C)
    (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T))
    (hrange : linearIntertwiners (ta A x) (ta B y) ≤
      (extendRationalTateHomMapAt A B ℓ T).range)
    (g : Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ)
    (hg : g ∈ linearIntertwiners (ta A x) (ta B y))
    (hq : Function.Bijective ((tm q).comp g)) :
    ∃ f : rationalIntertwiners x y, Function.Bijective (tm (comp0 A B C f.val q)) := by
  let e := rationalTateIntertwinersEquivOfRange x y T ℓ hinj hrange
  let h := (LinearMap.llcomp ℚ_[ℓ] (Rational A T ℓ) (Rational B T ℓ) (Rational C T ℓ)
    (tm q)).comp ((linearIntertwiners (ta A x) (ta B y)).subtype.comp e.toLinearMap)
  have he : Function.Bijective (h (e.symm ⟨g, hg⟩)) := by
    change Function.Bijective ((tm q).comp (e (e.symm ⟨g, hg⟩)).val)
    rw [e.apply_symm_apply]
    exact hq
  obtain ⟨f, hf⟩ := PadicTensor.exists_bijective h _ he
  refine ⟨f, ?_⟩
  change Function.Bijective ((tm q).comp ((1 : ℚ_[ℓ]) • tm f.val)) at hf
  rw [one_smul] at hf
  exact (rationalHomMap_comp T ℓ f.val q).symm ▸ hf

/-- If the Tate range contains the intertwiners of one field element,
an equivariant map inducing an isomorphism after projection yields a
rational equivariant morphism inducing a Tate isomorphism. -/
theorem exists_intertwiner [FiniteDimensional ℚ_[ℓ] (Rational A T ℓ)]
    (γ : M →+* End0 C) (q : Hom0 B C)
    (hproj : ∀ a, comp0 B B C (β a).asHom q = comp0 B C C q (γ a).asHom)
    (hinj : Function.Injective (extendRationalTateHomMapAt A B ℓ T))
    (a : M) (hrange : linearIntertwiners (ta A (α a)) (ta B (β a)) ≤
      (extendRationalTateHomMapAt A B ℓ T).range)
    (g : Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ)
    (hg : ∀ b, g ∈ linearIntertwiners (ta A (α b)) (ta B (β b)))
    (hq : Function.Bijective ((tm q).comp g)) :
    ∃ F : RationalTateIsomorphism T ℓ A C, ∀ b,
      comp0 A A C (α b).asHom F.hom = comp0 A C C F.hom (γ b).asHom := by
  obtain ⟨b, hb⟩ := Field.exists_primitive_element ℚ M
  have hb' : Algebra.adjoin ℚ {b} = ⊤ := by
    rw [← IntermediateField.adjoin_simple_toSubalgebra_of_isAlgebraic
      (Algebra.IsAlgebraic.isAlgebraic b), hb]
    rfl
  obtain ⟨f, hf⟩ := projected T ℓ (α b) (β b) q hinj
    ((generator T ℓ α β hb' a).trans hrange) g (hg b) hq
  have ht : tm f.val ∈ linearIntertwiners (ta A (α b)) (ta B (β b)) := by
    have h := (extendRationalTateIntertwiners (α b) (β b) T ℓ (1 ⊗ₜ[ℚ] f)).property
    rw [extendRationalTateIntertwiners_tmul, one_smul] at h
    exact h
  have hm (c : M) : comp0 A A B (α c).asHom f.val = comp0 A B B f.val (β c).asHom := by
    apply faithful T ℓ hinj
    refine (rationalHomMap_comp T ℓ (α c).asHom f.val).trans (Eq.trans ?_
      (rationalHomMap_comp T ℓ f.val (β c).asHom).symm)
    exact LinearMap.ext (mem_linearIntertwiners_iff.mp (generator T ℓ α β hb' c ht))
  refine ⟨⟨_, hf⟩, fun c => ?_⟩
  change comp0 A A C _ (comp0 A B C f.val q) = comp0 A C C (comp0 A B C f.val q) _
  rw [← comp0_assoc, hm, comp0_assoc, hproj, comp0_assoc]

section Geometric

variable {k : Type u} [Field k] {U V : AbelianScheme (Spec (.of k))}

private theorem generalized_inverse (x : Hom0 U V) :
    ∃ y : Hom0 V U, comp0 U V V x (comp0 V U V y x) = x := by
  obtain ⟨a, ha, f, hf⟩ := Rationalization.exists_integral_multiple x
  obtain ⟨g, d, hd, hg⟩ := exists_comp_comp_eq_nsmul f
  have hdQ : (d : ℚ) ≠ 0 := by exact_mod_cast hd.ne'
  have haQ : (a : ℚ) ≠ 0 := by exact_mod_cast ha
  have hx : x = (a : ℚ)⁻¹ • homToHom0 f := by
    change homToHom0 f = a • x at hf
    rw [hf, ← Int.cast_smul_eq_zsmul ℚ, inv_smul_smul₀ haQ]
  refine ⟨(a : ℚ) • ((d : ℚ)⁻¹ • homToHom0 g), ?_⟩
  have h : comp0 V U V ((a : ℚ) • ((d : ℚ)⁻¹ • homToHom0 g)) x =
      (d : ℚ)⁻¹ • comp0 V U V (homToHom0 g) (homToHom0 f) := by
    rw [hx, map_smul (comp0 V U V), LinearMap.smul_apply, map_smul, smul_inv_smul₀ haQ,
      map_smul, LinearMap.smul_apply]
  rw [h, hx, map_smul (comp0 U V V), LinearMap.smul_apply, map_smul, comp0_homToHom0,
    comp0_homToHom0, hg, map_nsmul, ← Nat.cast_smul_eq_nsmul ℚ, inv_smul_smul₀ hdQ]

variable [IsAlgClosed k]
local notation "pt" => Over.mk (𝟙 (Spec (CommRingCat.of k)))

private theorem inverse_exists (hℓ : (ℓ : k) ≠ 0)
    (F : RationalTateIsomorphism (pt) ℓ U V) :
    ∃ y : Hom0 V U, comp0 U V U F.hom y = id0 U ∧ comp0 V U V y F.hom = id0 V := by
  obtain ⟨y, hy⟩ := generalized_inverse F.hom
  have he := congrArg (rationalHomMap (pt) ℓ) hy
  unfold comp0 at he
  change rationalHomMap (pt) ℓ (Rationalization.comp _ _ _ F.hom
    (Rationalization.comp _ _ _ y F.hom)) = _ at he
  rw [rationalHomMap_comp, rationalHomMap_comp] at he
  refine ⟨y, ?_, ?_⟩
  · apply faithful (pt) ℓ (extendRationalTateHomMapAt_injective_at_identity U U ℓ hℓ)
    refine (rationalHomMap_comp (pt) ℓ F.hom y).trans (Eq.trans ?_
      (rationalHomMap_identity (pt) ℓ).symm)
    exact LinearMap.ext fun v => F.bijective.1 (LinearMap.congr_fun he v)
  · apply faithful (pt) ℓ (extendRationalTateHomMapAt_injective_at_identity V V ℓ hℓ)
    refine (rationalHomMap_comp (pt) ℓ y F.hom).trans (Eq.trans ?_
      (rationalHomMap_identity (pt) ℓ).symm)
    apply LinearMap.ext
    intro v
    obtain ⟨w, rfl⟩ := F.bijective.2 v
    exact LinearMap.congr_fun he w

/-- Over an algebraically closed field with invertible Tate prime, a
rational morphism inducing a Tate isomorphism is invertible. -/
def toIso (hℓ : (ℓ : k) ≠ 0) (F : RationalTateIsomorphism (pt) ℓ U V) :
    Rationalization.of U ≅ Rationalization.of V where
  hom := F.hom
  inv := (inverse_exists ℓ hℓ F).choose
  hom_inv_id := (inverse_exists ℓ hℓ F).choose_spec.1
  inv_hom_id := (inverse_exists ℓ hℓ F).choose_spec.2

end Geometric

end RationalTateIsomorphism
end Langlands.AbelianScheme

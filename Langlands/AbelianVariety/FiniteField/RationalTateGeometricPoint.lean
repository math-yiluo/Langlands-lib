import Langlands.AbelianVariety.FiniteField.RationalTateComparison
import Langlands.AbelianScheme.Tate.PrimeTestScheme

/-! # Rational Tate comparison at an arbitrary algebraic closure -/

noncomputable section

open CategoryTheory AlgebraicGeometry
open scoped TensorProduct

universe u

namespace Langlands.AbelianScheme.Tate.PrimeAdic

variable {S : Scheme.{u}} (A B : AbelianScheme S) {T T' : Over S} (ℓ : ℕ) [Fact ℓ.Prime]

/-- An isomorphism of test schemes induces a linear equivalence of the
actual rational prime Tate modules. -/
def rationalTestIso (i : T' ≅ T) : Rational A T ℓ ≃ₗ[ℚ_[ℓ]] Rational A T' ℓ where
  toLinearMap := rationalTestRestrict A ℓ i.hom
  invFun := rationalTestRestrict A ℓ i.inv
  left_inv x := by
    change (GroupScheme.Tate.PrimeAdic.rationalTestRestrict A.toGrp ℓ i.inv ∘ₗ
      GroupScheme.Tate.PrimeAdic.rationalTestRestrict A.toGrp ℓ i.hom) x = x
    rw [← GroupScheme.Tate.PrimeAdic.rationalTestRestrict_comp, Iso.inv_hom_id,
      GroupScheme.Tate.PrimeAdic.rationalTestRestrict_id, LinearMap.id_apply]
  right_inv x := by
    change (GroupScheme.Tate.PrimeAdic.rationalTestRestrict A.toGrp ℓ i.hom ∘ₗ
      GroupScheme.Tate.PrimeAdic.rationalTestRestrict A.toGrp ℓ i.inv) x = x
    rw [← GroupScheme.Tate.PrimeAdic.rationalTestRestrict_comp, Iso.hom_inv_id,
      GroupScheme.Tate.PrimeAdic.rationalTestRestrict_id, LinearMap.id_apply]

theorem rationalTestIso_homMap (i : T' ≅ T) (f : Hom0 A B) (x : Rational A T ℓ) :
    rationalTestIso B ℓ i (rationalHomMap T ℓ f x) =
      rationalHomMap T' ℓ f (rationalTestIso A ℓ i x) := by
  induction f using TensorProduct.inductionOn with
  | tmul q f =>
    simp only [rationalHomMap_tmul, LinearMap.smul_apply, map_rat_smul]
    exact congrArg (q • ·) (GroupScheme.Tate.PrimeAdic.rationalTestRestrict_map ℓ i.hom (groupHom f) x)
  | add f g hf hg => simp only [_root_.map_add, LinearMap.add_apply, hf, hg]

/-- The rational Tate action after extending the Hom scalars at a specified
test scheme. -/
def extendRationalTateHomMapAt (T : Over S) :
    ℚ_[ℓ] ⊗[ℚ] Hom0 A B →ₗ[ℚ_[ℓ]] (Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ) :=
  (rationalHomMap T ℓ : Hom0 A B →ₗ[ℚ] _).liftBaseChange ℚ_[ℓ]

theorem extendRationalTateHomMapAt_congr_point (i : T' ≅ T) (f : ℚ_[ℓ] ⊗[ℚ] Hom0 A B) :
    LinearEquiv.arrowCongr (rationalTestIso A ℓ i) (rationalTestIso B ℓ i)
        (extendRationalTateHomMapAt A B ℓ T f) =
      extendRationalTateHomMapAt A B ℓ T' f := by
  induction f using TensorProduct.inductionOn with
  | tmul c g =>
    simp only [extendRationalTateHomMapAt, LinearMap.liftBaseChange_tmul, map_smul]
    congr 1
    apply LinearMap.ext
    intro x
    change rationalTestIso B ℓ i
        (rationalHomMap T ℓ g ((rationalTestIso A ℓ i).symm x)) = rationalHomMap T' ℓ g x
    rw [rationalTestIso_homMap, LinearEquiv.apply_symm_apply]
  | add f g hf hg => simp only [_root_.map_add, hf, hg]

theorem extendRationalTateHomMapAt_injective_of_iso (i : T' ≅ T)
    (h : Function.Injective (extendRationalTateHomMapAt A B ℓ T)) :
    Function.Injective (extendRationalTateHomMapAt A B ℓ T') := by
  intro f g hfg
  apply h
  apply (LinearEquiv.arrowCongr (rationalTestIso A ℓ i) (rationalTestIso B ℓ i) :
    (Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational A T' ℓ →ₗ[ℚ_[ℓ]] Rational B T' ℓ)).injective
  rw [extendRationalTateHomMapAt_congr_point, extendRationalTateHomMapAt_congr_point, hfg]

end Langlands.AbelianScheme.Tate.PrimeAdic

namespace Langlands.AbelianScheme

open AbelianVariety Tate.PrimeAdic

variable {k Ω : Type u} [Field k] [Finite k] [Field Ω] [Algebra k Ω] [IsAlgClosure k Ω]
variable (A B : AbelianScheme (Spec (.of k))) (ℓ : ℕ) [Fact ℓ.Prime]

local notation "TΩ" => Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k Ω)))

set_option backward.isDefEq.respectTransparency false in
private def algClosureTestIso : (TΩ) ≅ Scheme.specAlgebraicClosure k := by
  let e := IsAlgClosure.equiv k (AlgebraicClosure k) Ω
  let f := CommRingCat.ofHom e.toRingHom
  let _ : IsIso f := ⟨⟨CommRingCat.ofHom e.symm.toRingHom, by ext; simp [f],
    by ext; simp [f]⟩⟩
  exact Over.isoMk (asIso (Spec.map f)) (by
    change Spec.map f ≫ Spec.map (CommRingCat.ofHom (algebraMap k (AlgebraicClosure k))) =
      Spec.map (CommRingCat.ofHom (algebraMap k Ω))
    rw [← Spec.map_comp, ← CommRingCat.ofHom_comp]
    congr 1
    ext r
    exact e.commutes r)

set_option backward.isDefEq.respectTransparency false in
/-- The Frobenius-intertwiner comparison can use any algebraic closure of
the finite field as the geometric test scheme. -/
theorem hasRationalTateFrobeniusRange_at_algClosure (hℓ : (ℓ : k) ≠ 0) :
    (extendRationalTateHomMapAt A B ℓ (TΩ)).range =
      linearIntertwiners (rationalMap (TΩ) ℓ (fieldFrobenius A).asHom)
        (rationalMap (TΩ) ℓ (fieldFrobenius B).asHom) := by
  let i := algClosureTestIso (k := k) (Ω := Ω)
  let T := Scheme.specAlgebraicClosure k
  let eA := rationalTestIso A ℓ i
  let eB := rationalTestIso B ℓ i
  let C : (Rational A T ℓ →ₗ[ℚ_[ℓ]] Rational B T ℓ) ≃ₗ[ℚ_[ℓ]]
      (Rational A (TΩ) ℓ →ₗ[ℚ_[ℓ]] Rational B (TΩ) ℓ) :=
    LinearEquiv.arrowCongr eA eB
  have hrange := hasRationalTateFrobeniusRange A B ℓ hℓ
  change (extendRationalTateHomMapAt A B ℓ T).range =
    linearIntertwiners (rationalMap T ℓ (fieldFrobenius A).asHom)
      (rationalMap T ℓ (fieldFrobenius B).asHom) at hrange
  have hA (x : Rational A T ℓ) :
      eA (rationalMap T ℓ (fieldFrobenius A).asHom x) =
        rationalMap (TΩ) ℓ (fieldFrobenius A).asHom (eA x) :=
    GroupScheme.Tate.PrimeAdic.rationalTestRestrict_map ℓ i.hom (groupHom (fieldFrobenius A).asHom) x
  have hB (x : Rational B T ℓ) :
      eB (rationalMap T ℓ (fieldFrobenius B).asHom x) =
        rationalMap (TΩ) ℓ (fieldFrobenius B).asHom (eB x) :=
    GroupScheme.Tate.PrimeAdic.rationalTestRestrict_map ℓ i.hom (groupHom (fieldFrobenius B).asHom) x
  ext g
  obtain ⟨g, rfl⟩ := C.surjective g
  have hRg : C g ∈ (extendRationalTateHomMapAt A B ℓ (TΩ)).range ↔
      g ∈ (extendRationalTateHomMapAt A B ℓ T).range := by
    constructor
    · rintro ⟨z, hz⟩
      refine ⟨z, C.injective ?_⟩
      exact (extendRationalTateHomMapAt_congr_point A B ℓ i z).trans hz
    · rintro ⟨z, rfl⟩
      exact ⟨z, (extendRationalTateHomMapAt_congr_point A B ℓ i z).symm⟩
  rw [hRg, hrange, mem_linearIntertwiners_iff, mem_linearIntertwiners_iff]
  constructor
  · intro h x
    obtain ⟨y, rfl⟩ := eA.surjective x
    change eB (g (eA.symm (rationalMap (TΩ) ℓ (fieldFrobenius A).asHom (eA y)))) =
      rationalMap (TΩ) ℓ (fieldFrobenius B).asHom (eB (g (eA.symm (eA y))))
    rw [← hA, eA.symm_apply_apply, eA.symm_apply_apply, h, hB]
  · intro h y
    have hh := h (eA y)
    change eB (g (eA.symm (rationalMap (TΩ) ℓ (fieldFrobenius A).asHom (eA y)))) =
      rationalMap (TΩ) ℓ (fieldFrobenius B).asHom (eB (g (eA.symm (eA y)))) at hh
    rw [← hA, eA.symm_apply_apply, eA.symm_apply_apply, ← hB] at hh
    exact eB.injective hh

/-- The Tate map is injective at any algebraic closure of a finite field,
for primes invertible in the field. -/
theorem extendRationalTateHomMapAt_injective_at_algClosure (hℓ : (ℓ : k) ≠ 0) :
    Function.Injective (extendRationalTateHomMapAt A B ℓ (TΩ)) :=
  extendRationalTateHomMapAt_injective_of_iso A B ℓ (algClosureTestIso (Ω := Ω))
    (extendRationalTateHomMap_injective_of_finiteField A B ℓ hℓ)

end Langlands.AbelianScheme

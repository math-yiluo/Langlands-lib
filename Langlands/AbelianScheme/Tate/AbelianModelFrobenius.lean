import Batteries.Tactic.OpenPrivate
import Langlands.AbelianScheme.Tate.SplitTorusModelFrobenius
import Langlands.AbelianVariety.FiniteField.RationalTateGeometricPoint

/-! # Arithmetic Frobenius from an abelian model -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.Tate.PrimeAdic
open scoped CategoryTheory.MonObj Padic

namespace Langlands.AbelianScheme

variable {F k : Type u} [Field F] [Finite F] [Field k] [Algebra F k]

local notation "b" => Spec.algebraMap F k
local notation "φ" => arithmeticFrobeniusTest F k

private theorem absoluteFrobenius_test :
    (φ).asHom.left = (Spec.algebraMap F k).absoluteFrobenius 1 := by
  obtain ⟨ψ, hψ, h⟩ := arithmeticFrobeniusTest_left F k
  rw [hψ, Scheme.Hom.absoluteFrobenius]
  change _ = (Spec (.of k)).iterateFrobenius FiniteField.ringChar_prime
    (Scheme.Hom.natCast_ringChar_eq_zero (Spec.map (CommRingCat.ofHom (algebraMap F k)))) _
  rw [Scheme.iterateFrobenius_Spec _ _ (by
    change (ringChar F : k) = 0
    simpa only [map_natCast, map_zero] using congrArg (algebraMap F k) (CharP.cast_eq_zero F (ringChar F)))]
  congr 1
  ext z
  simp only [CommRingCat.hom_ofHom, iterateFrobeniusOfPrime_apply, mul_one]
  change ψ z = z ^ (ringChar F ^ Nat.log (ringChar F) (Nat.card F))
  rw [FiniteField.ringChar_pow_log_card, h]

/-- On points over any extension of the model field, arithmetic Frobenius acts
by postcomposition with the field Frobenius endomorphism. -/
theorem precompPoints_arithmeticFrobeniusTest (A : AbelianScheme (Spec (.of F))) :
    precompPoints (φ).asHom A.toGrp =
      postcompPoints (Over.mk b) (groupHom (fieldFrobenius A).asHom) := by
  ext x : 1
  apply Over.OverMorphism.ext
  change (φ).asHom.left ≫ x.left = x.left ≫ A.X.hom.absoluteFrobenius 1
  rw [absoluteFrobenius_test]
  simpa only [Over.w] using! Scheme.Hom.absoluteFrobenius_naturality x.left A.X.hom 1

open private algClosureTestIso from Langlands.AbelianVariety.FiniteField.RationalTateGeometricPoint

variable [IsAlgClosure F k] {A : AbelianScheme (Spec (.of F))}
  {X : Grp (Over (Spec (.of k)))} [IsCommMonObj X.X]
  (e : X ≅ (Over.pullback (Spec.algebraMap F k)).mapGrp.obj A.toGrp)
  (ℓ : ℕ) [Fact ℓ.Prime]

/-- Identify the Tate module of sections with the usual rational Tate module of
an abelian model using the chosen comparison of algebraic closures. -/
def abelianModelTateEquiv : Rational X (Over.mk (𝟙 _)) ℓ ≃ₗ[ℚ_[ℓ]]
    Tate.PrimeAdic.Rational A (Scheme.specAlgebraicClosure F) ℓ :=
  (modelTateEquiv e ℓ).trans
    (Tate.PrimeAdic.rationalTestIso A ℓ (algClosureTestIso (k := F) (Ω := k))).symm

theorem abelianModelTateEquiv_action (x : Rational X (Over.mk (𝟙 _)) ℓ) :
    abelianModelTateEquiv e ℓ (modelTateAction e ℓ (φ).asHom x) =
      rationalTateFrobenius A ℓ (abelianModelTateEquiv e ℓ x) := by
  let i := algClosureTestIso (k := F) (Ω := k)
  let t := Tate.PrimeAdic.rationalTestIso A ℓ i
  change t.symm (modelTateEquiv e ℓ (modelTateAction e ℓ (φ).asHom x)) =
    rationalTateFrobenius A ℓ (t.symm (modelTateEquiv e ℓ x))
  rw [LinearEquiv.symm_apply_eq, modelTateEquiv_action, precompPoints_arithmeticFrobeniusTest,
    rationalPointMap_postcompPoints]
  have h : ∀ y, t (rationalTateFrobenius A ℓ y) =
      rationalMap (Over.mk b) ℓ (groupHom (fieldFrobenius A).asHom) (t y) :=
    fun y => rationalTestRestrict_map ℓ i.hom (groupHom (fieldFrobenius A).asHom) y
  rw [h, t.apply_symm_apply]

theorem abelianModelTateEquiv_action_pow (n : ℕ) (x : Rational X (Over.mk (𝟙 _)) ℓ) :
    abelianModelTateEquiv e ℓ (modelTateAction e ℓ (φ ^ n).asHom x) =
      (rationalTateFrobenius A ℓ ^ n) (abelianModelTateEquiv e ℓ x) := by
  rw [modelTateAction_pow]
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ', pow_succ' (rationalTateFrobenius A ℓ), Module.End.mul_apply,
      Module.End.mul_apply, abelianModelTateEquiv_action, ih]

end Langlands.AbelianScheme

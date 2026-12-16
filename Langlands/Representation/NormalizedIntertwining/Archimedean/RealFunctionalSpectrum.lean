import Langlands.Representation.NormalizedIntertwining.Archimedean.RealDualExteriorImage
import Langlands.Representation.RealReductive.HighestWeightTensorSeparation
import Mathlib.Order.Preorder.Finite

/-! # Reading a central character from a triangular family of functionals -/
set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192
noncomputable section
namespace Langlands.NormalizedIntertwining.Archimedean.HighestStep
open Langlands.Archimedean Langlands.RealReductive Langlands.Algebra
open Langlands.Automorphic.ComplexPlaceParameter UniversalEnvelopingAlgebra
open LieEnvelopingEquiv (enveloping)
attribute [local instance 100] LieRing.ofAssociativeRing

variable {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
  (π : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)

/-- The scalar formula for a particular functional, including on a central image. -/
theorem functional_central (p : Module.Dual ℂ W) (lam : Fin n → ℂ)
    (hd : ∀ a w, p (realUnits π a a w) = (lam a + rho n a) * p w)
    (hu : ∀ a b, a < b → ∀ w, p (realUnits π a b w) = 0)
    (z : (glReal n).envelopingCenter) (w : W) :
    p (lift ℂ π z.val w) = dualExteriorCharacter lam z * p w := by
  let A := (lift ℂ π).comp (enveloping (realOrdinaryLieMatrix n)).symm.toAlgHom
  have ha (a b : Fin n) : A (VermaGL.unitU n a b) = realUnits π a b := by
    change lift ℂ π ((enveloping (realOrdinaryLieMatrix n)).symm (ι ℂ (Matrix.single a b 1))) = _
    have he : (enveloping (realOrdinaryLieMatrix n)).symm (ι ℂ (Matrix.single a b 1)) =
        ι ℂ ((realOrdinaryLieMatrix n).symm (Matrix.single a b 1)) := by
      apply (enveloping (realOrdinaryLieMatrix n)).injective
      rw [AlgEquiv.apply_symm_apply,LieEnvelopingEquiv.enveloping_generator,LieEquiv.apply_symm_apply]
    rw [he,lift_ι_apply]
    rfl
  have haz : A (realOrdinaryMatrixCenter n z).val = lift ℂ π z.val := by
    change lift ℂ π ((enveloping (realOrdinaryLieMatrix n)).symm
      (enveloping (realOrdinaryLieMatrix n) z.val)) = _
    rw [AlgEquiv.symm_apply_apply]
  have h := VermaShifted.character_apply_functional n (fun a => lam a + rho n a) A p
    (fun i j hij w => by rw [ha]; exact hu i j hij w) (fun i w => by rw [ha]; exact hd i w)
    (realOrdinaryMatrixCenter n z) w
  rw [haz] at h
  rw [← realPairedCharacterCoordinates (Equiv.refl _) (fun _ => rfl) lam z] at h
  exact h

/-- Some functional of minimum surviving degree identifies the character. A
witness for this functional also annihilates all lower coefficients, even
when acted upon once by any matrix unit. -/
def RealFunctionalSpectrum : Prop :=
  ∀ {n : ℕ} {W : Type} [AddCommGroup W] [Module ℂ W]
    (π : (glReal n).complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ W)
    {I : Type} [Finite I] (p : I → Module.Dual ℂ W) (d : I → ℕ)
    (lam : I → Fin n → ℂ) (χ : (glReal n).envelopingCenter →ₐ[ℂ] ℂ),
    (∀ i a w, p i (realUnits π a a w) = (lam i a + rho n a) * p i w) →
    (∀ i a b, a < b → ∀ w, (∀ j, d j < d i → p j w = 0) → p i (realUnits π a b w) = 0) →
    (∀ z : (glReal n).envelopingCenter, χ z = 1 → ∃ i w, p i (lift ℂ π z.val w) ≠ 0) →
    ∃ i, χ = dualExteriorCharacter (lam i) ∧ ∃ w, p i w ≠ 0 ∧
      ∀ j, d j < d i → p j w = 0 ∧ ∀ a b, p j (realUnits π a b w) = 0

#check RealFunctionalSpectrum

theorem realFunctionalSpectrum : RealFunctionalSpectrum := by
  classical
  intro n W _ _ π I _ p d lam χ hd hu hn
  let S : Set (glReal n).envelopingCenter := {z | χ z = 1}
  let killed (z : (glReal n).envelopingCenter) : Set I := {i | ∀ w, p i (lift ℂ π z.val w) = 0}
  obtain ⟨z,hz,hmax⟩ := Set.Finite.exists_maximalFor' killed S (Set.toFinite _)
    ⟨1,map_one χ⟩
  change χ z = 1 at hz
  obtain ⟨k,w,hw⟩ := hn z hz
  have hk : k ∈ (killed z)ᶜ := fun h => hw (h w)
  obtain ⟨i,hi,hmin⟩ := Set.Finite.exists_minimalFor d (killed z)ᶜ (Set.toFinite _) ⟨k,hk⟩
  have low (j : I) (hj : d j < d i) (v : W) : p j (lift ℂ π z.val v) = 0 := by
    have hj' : j ∈ killed z := by
      by_contra hj'
      exact hj.not_ge (hmin (show j ∈ (killed z)ᶜ from hj') hj.le)
    exact hj' v
  have comm (a b : Fin n) (v : W) : lift ℂ π z.val (realUnits π a b v) =
      realUnits π a b (lift ℂ π z.val v) := lift_center_commutes_lie π z _ v
  refine ⟨i,?_,?_⟩
  · by_contra hne
    obtain ⟨t,ht,ht'⟩ : ∃ t : (glReal n).envelopingCenter, χ t = 1 ∧ dualExteriorCharacter (lam i) t = 0 :=
      exists_normalizedCentralDifference χ _ hne
    have hle : killed z ≤ killed (z*t) := by
      intro j hj v
      rw [Subalgebra.coe_mul,map_mul,Module.End.mul_apply]
      exact hj _
    apply hi
    apply hmax (show z*t ∈ S by change χ (z*t) = 1; rw [map_mul,hz,ht,one_mul]) hle
    intro v
    have h := functional_central π ((p i).comp (lift ℂ π z.val)) (lam i)
      (fun a w => by simp only [LinearMap.comp_apply,comm,hd])
      (fun a b hab w => by
        rw [LinearMap.comp_apply,comm]
        exact hu i a b hab _ (fun j hj => low j hj w)) t v
    rw [ht',zero_mul,LinearMap.comp_apply] at h
    rw [Subalgebra.coe_mul,map_mul,Module.End.mul_apply]
    exact h
  · obtain ⟨v,hv⟩ : ∃ v, p i (lift ℂ π z.val v) ≠ 0 := by
      by_contra! hh
      exact hi hh
    refine ⟨_,hv,fun j hj => ⟨low j hj v,fun a b => ?_⟩⟩
    rw [← comm]
    exact low j hj _

end Langlands.NormalizedIntertwining.Archimedean.HighestStep

import Langlands.GroupScheme.Loop.PicardKernel
import Langlands.CommutativeAlgebra.PowerSeriesIndexProof
import Langlands.GroupScheme.Lie.FiniteDimensional

/-! # Differentiating a quotient of positive loop groups -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry PowerSeries
open scoped CategoryTheory.MonObj CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1200000

namespace Langlands.GroupScheme.Loop

section Disc

variable (K : Type u) [CommRing K]

private def dualDiscMap : DualNumber (PowerSeries K) →ₐ[PowerSeries K] PowerSeries (DualNumber K) :=
  DualNumber.lift ⟨(Algebra.ofId _ _, C DualNumber.eps), by
    change C (DualNumber.eps : DualNumber K) * C DualNumber.eps = 0 ∧ _
    exact ⟨by rw [← map_mul, DualNumber.eps_mul_eps, map_zero], fun _ => Commute.all _ _⟩⟩

private theorem coeff_dualDiscMap (z : DualNumber (PowerSeries K)) (n : ℕ) :
    coeff n (dualDiscMap K z) = (⟨coeff n z.fst, coeff n z.snd⟩ : DualNumber K) := by
  change coeff n (PowerSeries.map (algebraMap K (DualNumber K)) z.fst +
    PowerSeries.map (algebraMap K (DualNumber K)) z.snd * C DualNumber.eps) = _
  rw [map_add, coeff_mul_C, coeff_map, coeff_map]
  change (TrivSqZeroExt.inl _ + TrivSqZeroExt.inl _ * (DualNumber.eps : DualNumber K)) = _
  apply TrivSqZeroExt.ext <;> simp

/-- The dual numbers commute with formation of the formal disc. -/
def dualDiscEquiv : DualNumber (PowerSeries K) ≃ₐ[PowerSeries K] PowerSeries (DualNumber K) :=
  AlgEquiv.ofBijective (dualDiscMap K) (by
    constructor
    · intro x y h
      have he (n : ℕ) := congrArg (coeff n) h
      simp only [coeff_dualDiscMap] at he
      apply TrivSqZeroExt.ext
      · exact PowerSeries.ext fun n => congrArg TrivSqZeroExt.fst (he n)
      · exact PowerSeries.ext fun n => congrArg TrivSqZeroExt.snd (he n)
    · intro x
      refine ⟨⟨PowerSeries.mk fun n => (coeff n x).fst,
        PowerSeries.mk fun n => (coeff n x).snd⟩, PowerSeries.ext fun n => ?_⟩
      rw [coeff_dualDiscMap]
      change (⟨coeff n (PowerSeries.mk fun n => (coeff n x).fst),
        coeff n (PowerSeries.mk fun n => (coeff n x).snd)⟩ : DualNumber K) = coeff n x
      rw [coeff_mk, coeff_mk]
      rfl)

open GeneralLinear.DualNumber in
theorem dualDiscEquiv_scale (c : K) :
    (dualDiscEquiv K).toAlgHom.comp (epsilonScaleAlg (R := CommRingCat.of (PowerSeries K)) (C c)) =
      (discMap (k := CommRingCat.of K) (CommAlgCat.ofHom (epsilonScaleAlg (R := CommRingCat.of K) c))).comp
        (dualDiscEquiv K).toAlgHom := by
  apply AlgHom.ext
  intro z
  apply PowerSeries.ext
  intro n
  change coeff n (dualDiscMap K (epsilonScale (C c) z)) =
    coeff n (PowerSeries.map (epsilonScale c).toRingHom (dualDiscMap K z))
  rw [coeff_dualDiscMap, coeff_map, coeff_dualDiscMap, epsilonScale_fst, epsilonScale_snd,
    coeff_C_mul]
  symm
  apply TrivSqZeroExt.ext
  · exact epsilonScale_fst c _
  · exact epsilonScale_snd c _

end Disc

namespace Differential

open GeneralLinear.DualNumber (epsilonScaleAlg epsilonScale_fst epsilonScale_snd)
open Langlands.GroupScheme.Lie

private theorem scale_zero {R : CommRingCat.{u}} (G : GroupScheme (Spec R))
    (x : AffinePoints G (DualNumber R)) :
    affineMap G (epsilonScaleAlg (R := R) (0 : R)) x = constant G (reduction G x) := by
  rw [constant, reduction, ← affineMap_comp]
  congr 2
  apply AlgHom.ext
  intro z
  apply TrivSqZeroExt.ext
  · exact epsilonScale_fst _ _
  · rw [show (epsilonScaleAlg (R := R) (0 : R) z).snd = 0 * z.snd from epsilonScale_snd _ _,
      zero_mul]
    rfl

private def normalize {R : CommRingCat.{u}} (G : GroupScheme (Spec R))
    (x : AffinePoints G (DualNumber R)) : lieKernel G R :=
  ⟨x / constant G (reduction G x), by
    change reduction G _ = 1
    rw [map_div, reduction_constant, div_self']⟩

variable {K : Type u} [Field K]
  {G H : GroupScheme (Spec (CommRingCat.of (PowerSeries K)))}
  {Q : GroupScheme (Spec (CommRingCat.of K))}

local notation "𝓡" => CommRingCat.of (PowerSeries K)
local notation "𝕜" => CommRingCat.of K
local notation "D" => CommAlgCat.of 𝕜 (DualNumber K)

variable (q : positive (k := CommRingCat.of K) H ⟶ Q.affinePointFunctor)

private def dualComponent : AffinePoints H (PowerSeries (DualNumber K)) →* AffinePoints Q (DualNumber K) :=
  (q.app D).hom

/-- Apply the positive quotient after interchanging dual numbers and series. -/
def onDual : AffinePoints H (DualNumber (PowerSeries K)) →* AffinePoints Q (DualNumber K) :=
  (dualComponent q).comp (affineMap H (dualDiscEquiv K).toAlgHom)

theorem onDual_scale (c : K) (x : AffinePoints H (DualNumber (PowerSeries K))) :
    onDual q (affineMap H (epsilonScaleAlg (R := 𝓡) (C c)) x) =
      affineMap Q (epsilonScaleAlg (R := 𝕜) c) (onDual q x) := by
  unfold onDual
  rw [MonoidHom.comp_apply, ← affineMap_comp, dualDiscEquiv_scale, affineMap_comp]
  exact ConcreteCategory.congr_hom (q.naturality (CommAlgCat.ofHom (epsilonScaleAlg (R := 𝕜) c)))
    (affineMap H (dualDiscEquiv K).toAlgHom x)

theorem onDual_constant (x : AffinePoints H (DualNumber (PowerSeries K))) :
    onDual q (constant H (reduction H x)) = constant Q (reduction Q (onDual q x)) := by
  have h := onDual_scale q 0 x
  rw [map_zero, scale_zero, scale_zero] at h
  exact h

/-- The differential with its multiplicative group law. -/
def tangent : lieKernel H (PowerSeries K) →* lieKernel Q K :=
  ((onDual q).comp (lieKernel H (PowerSeries K)).subtype).codRestrict _ fun x => by
    change reduction Q (onDual q x.val) = 1
    have h := onDual_constant q x.val
    rw [show reduction H x.val = 1 from x.property, map_one, map_one] at h
    simpa only [map_one, reduction_constant] using congrArg (reduction Q) h.symm

theorem tangent_surjective
    (hlift : ∀ y : lieKernel Q K, ∃ x : (positive (k := 𝕜) H).obj D, q.app D x = y.val) :
    Function.Surjective (tangent q) := by
  intro y
  obtain ⟨x, hx⟩ := hlift y
  let z := affineMap H (dualDiscEquiv K).symm.toAlgHom x
  have hz : onDual q z = y.val := by
    unfold onDual z
    rw [MonoidHom.comp_apply, ← affineMap_comp, show (dualDiscEquiv K).toAlgHom.comp
      (dualDiscEquiv K).symm.toAlgHom = AlgHom.id _ _ from
        AlgHom.ext fun a => (dualDiscEquiv K).apply_symm_apply a,
      affineMap_id]
    exact hx
  refine ⟨normalize H z, Subtype.ext ?_⟩
  change onDual q (z / constant H (reduction H z)) = y.val
  rw [map_div, onDual_constant, hz, show reduction Q y.val = 1 from y.property, map_one, div_one]

variable (f : G ⟶ H)

private theorem map_preimage (x : AffinePoints H (DualNumber (PowerSeries K))) :
    (∃ z : AffinePoints G (PowerSeries (DualNumber K)), z ≫ f.hom.hom =
        affineMap H (dualDiscEquiv K).toAlgHom x) ↔
    ∃ z : AffinePoints G (DualNumber (PowerSeries K)), z ≫ f.hom.hom = x := by
  constructor
  · rintro ⟨z, hz⟩
    refine ⟨affineMap G (dualDiscEquiv K).symm.toAlgHom z, ?_⟩
    change affineMap H (dualDiscEquiv K).symm.toAlgHom (z ≫ f.hom.hom) = x
    rw [hz, ← affineMap_comp, show (dualDiscEquiv K).symm.toAlgHom.comp
      (dualDiscEquiv K).toAlgHom = AlgHom.id _ _ from
        AlgHom.ext fun a => (dualDiscEquiv K).symm_apply_apply a, affineMap_id]
  · rintro ⟨z, rfl⟩
    exact ⟨affineMap G (dualDiscEquiv K).toAlgHom z, rfl⟩

private theorem target_normalize (x : lieKernel H (PowerSeries K))
    (z : AffinePoints G (DualNumber (PowerSeries K))) (hz : z ≫ f.hom.hom = x.val) :
    targetMap f (PowerSeries K) (normalize G z) = x := by
  apply Subtype.ext
  let m := G.affinePointsTarget f (CommAlgCat.of 𝓡 (DualNumber (PowerSeries K)))
  change m (z / constant G (reduction G z)) = x.val
  rw [map_div, show m z = x.val from hz]
  change x.val / constant H (reduction H (z ≫ f.hom.hom)) = x.val
  rw [hz, show reduction H x.val = 1 from x.property, map_one, div_one]

theorem tangent_exact
    (hexact : ∀ y : (positive (k := 𝕜) H).obj D, q.app D y = 1 ↔
      ∃ z : (positive (k := 𝕜) G).obj D, z ≫ f.hom.hom = y)
    (x : lieKernel H (PowerSeries K)) :
    tangent q x = 1 ↔ ∃ z, targetMap f (PowerSeries K) z = x := by
  rw [Subtype.ext_iff]
  change q.app D (affineMap H (dualDiscEquiv K).toAlgHom x.val) = 1 ↔ _
  rw [hexact]
  refine (map_preimage f x.val).trans ?_
  constructor
  · rintro ⟨z, hz⟩
    exact ⟨normalize G z, target_normalize f x z hz⟩
  · rintro ⟨z, rfl⟩
    exact ⟨z.val, rfl⟩

private theorem length_eq_of_exact {M : Type u} [AddCommGroup M] [Module (PowerSeries K) M]
    {N : Type u} [AddCommGroup N] [Module K N] [Module.Finite K N]
    (P : Submodule (PowerSeries K) M) (a : M → N)
    (ha : ∀ x y, a (x + y) = a x + a y) (hs : ∀ c : K, ∀ x, a (C c • x) = c • a x)
    (hker : ∀ x, a x = 0 ↔ x ∈ P) (hsurj : Function.Surjective a) :
    Module.length (PowerSeries K) (M ⧸ P) = (Module.finrank K N : ℕ∞) := by
  let := Module.restrictScalars K (PowerSeries K) M
  let := IsScalarTower.restrictScalars K (PowerSeries K) M
  let b : M →ₗ[K] N := { toFun := a, map_add' := ha, map_smul' := hs }
  have hb : LinearMap.ker b = P.restrictScalars K := Submodule.ext hker
  rw [← CommutativeAlgebra.powerSeries_length_eq K,
    ← (Submodule.Quotient.restrictScalarsEquiv K P).length_eq, ← hb,
    (b.quotKerEquivOfSurjective hsurj).length_eq, Module.length_eq_finrank]

/-- The length of the cokernel of the differential equals the number of tangent
parameters of the quotient, assuming exactness and tangent lifts on dual numbers. -/
theorem lieColength_eq [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
    [IsAffineHom Q.X.hom] [LocallyOfFiniteType Q.X.hom]
    (hexact : ∀ y : (positive (k := 𝕜) H).obj D, q.app D y = 1 ↔
      ∃ z : (positive (k := 𝕜) G).obj D, z ≫ f.hom.hom = y)
    (hlift : ∀ y : lieKernel Q K, ∃ x : (positive (k := 𝕜) H).obj D, q.app D x = y.val) :
    lieColength f = (Module.finrank K (Additive (lieKernel Q K)) : ℕ∞) := by
  apply length_eq_of_exact (LinearMap.range (targetMapLinear f (PowerSeries K)))
    (fun x => Additive.ofMul (tangent q x.toMul))
  · exact fun x y => congrArg Additive.ofMul (map_mul (tangent q) x.toMul y.toMul)
  · intro c x
    apply Additive.toMul.injective
    apply Subtype.ext
    exact onDual_scale q c x.toMul.val
  · intro x
    change tangent q x.toMul = 1 ↔ ∃ z : Additive (lieKernel G (PowerSeries K)),
      targetMapLinear f (PowerSeries K) z = x
    exact tangent_exact q f hexact x.toMul
  · intro y
    obtain ⟨x, hx⟩ := tangent_surjective q hlift y.toMul
    exact ⟨Additive.ofMul x, congrArg Additive.ofMul hx⟩

end Differential

end Langlands.GroupScheme.Loop

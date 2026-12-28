import Langlands.Endoscopy.Weighted.CoverPowerSection
import Langlands.Endoscopy.Weighted.TorusInertiaProduct
import Langlands.GroupScheme.Torus.GaloisCharacterFunctor
import Langlands.GroupScheme.Torus.InducedProducts
import Langlands.GroupScheme.SemidirectProduct

/-! # From a power section to a product isogeny on geometric characters -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme

namespace Langlands.Endoscopy.Weighted
universe u
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option synthInstance.maxHeartbeats 160000

namespace CentralProjection.PowerSection
variable {S : Scheme.{u}} {A T : CommGroupScheme S} {n : ℕ} {f : A ⟶ T}
  (D : PowerSection (CommGroupScheme.groupHom f) n)

/-- The defect of multiplicativity is killed by the original exponent. -/
theorem lift_mul_pow {V : Over S} (x y : V ⟶ T.X) :
    ((x * y) ≫ D.lift) ^ n = (x ≫ D.lift) ^ n * (y ≫ D.lift) ^ n := by
  have he : ((x * y) ≫ D.lift) ≫ (CommGroupScheme.groupHom f).hom.hom =
      ((x ≫ D.lift) * (y ≫ D.lift)) ≫ (CommGroupScheme.groupHom f).hom.hom := by
    rw [MonObj.mul_comp (x ≫ D.lift) (y ≫ D.lift) (CommGroupScheme.groupHom f).hom.hom,
      D.image_lift, D.image_lift, D.image_lift, mul_pow]
  rw [← mul_pow, ← D.lift_image ((x * y) ≫ D.lift),
    ← D.lift_image ((x ≫ D.lift) * (y ≫ D.lift)), he]

/-- A homomorphism inverse up to multiplication by `n²`. -/
def returnMap : T ⟶ A := by
  have : IsMonHom (D.lift ^ n) := Semidirect.isMonHom_of_mul_comp _ fun x y => by
    rw [MonObj.comp_pow, MonObj.comp_pow, MonObj.comp_pow, D.lift_mul_pow]
  exact Additive.ofMul (Grp.homMk (D.lift ^ n))

private theorem nsmul_id_hom (P : CommGroupScheme S) (m : ℕ) :
    (Additive.toMul (m • 𝟙 P)).hom.hom = (𝟙 P.X) ^ m := by
  induction m with
  | zero => rw [zero_smul, pow_zero]; rfl
  | succ m ih =>
    rw [succ_nsmul, pow_succ, ← ih]
    rfl

theorem comp_returnMap : f ≫ D.returnMap = (n * n) • 𝟙 A := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  rw [nsmul_id_hom]
  change (CommGroupScheme.groupHom f).hom.hom ≫ (D.lift ^ n) = (𝟙 A.X) ^ (n * n)
  rw [MonObj.comp_pow, D.source, pow_mul]

theorem returnMap_comp : D.returnMap ≫ f = (n * n) • 𝟙 T := by
  apply Additive.toMul.injective
  apply Grp.hom_ext
  rw [nsmul_id_hom]
  change (D.lift ^ n) ≫ (CommGroupScheme.groupHom f).hom.hom = (𝟙 T.X) ^ (n * n)
  rw [MonObj.pow_comp, D.target, pow_mul]

end CentralProjection.PowerSection

namespace TorusIndex
open characterLattice CentralProjection
variable {F : Type u} [Field F] (K : Type u) [Field K] [Algebra F K]
  {T Z W : CommGroupScheme (Spec (CommRingCat.of F))}
local notation "B" => CommGroupScheme.baseChange (algebraBaseMap F K)

private theorem mul_pullback {A : CommGroupScheme (Spec (CommRingCat.of F))}
    (f : A ⟶ T) (g : T ⟶ A) (n : ℕ) (hg : g ≫ f = n • 𝟙 T)
    (x : characterLattice ((B).obj T)) :
    pullback ((B).map g) (pullback ((B).map f) x) = n • x := by
  rw [pullback_apply, pullback_apply, ← Category.assoc, ← Functor.map_comp, hg,
    Functor.map_nsmul, CategoryTheory.Functor.map_id, Preadditive.nsmul_comp, Category.id_comp]

/-- Restriction to the two factors and return along the squared power section. -/
def ofPowerSection {n : ℕ} (hn : 0 < n) (f : CommGroupScheme.prod Z W ⟶ T)
    (D : PowerSection (CommGroupScheme.groupHom f) n) :
    ProductIsogeny (galoisRepresentation F K T) (galoisRepresentation F K Z)
      (galoisRepresentation F K W) := by
  let E : characterLattice ((B).obj (CommGroupScheme.prod Z W)) ≃ₗ[ℤ]
      characterLattice ((B).obj Z) × characterLattice ((B).obj W) :=
    (baseChangeProdEquiv (algebraBaseMap F K) Z W).toIntLinearEquiv
  let a := pullback ((B).map f)
  let b := pullback ((B).map D.returnMap)
  refine ⟨n * n, Nat.mul_pos hn hn, E.toLinearMap.comp a, b.comp E.symm.toLinearMap,
    ?_, ?_, ?_, ?_⟩
  · intro σ x
    change E ((B).map f ≫ galoisRepresentation F K T σ x) = _
    rw [← galoisRepresentation_naturality]
    exact baseChangeProdEquiv_galois F K Z W σ (a x)
  · intro σ y z
    have he : E.symm (galoisRepresentation F K Z σ y, galoisRepresentation F K W σ z) =
        galoisRepresentation F K (CommGroupScheme.prod Z W) σ (E.symm (y,z)) := by
      apply E.injective
      rw [E.apply_symm_apply]
      have h := baseChangeProdEquiv_galois F K Z W σ (E.symm (y,z))
      change E _ = (galoisRepresentation F K Z σ (E (E.symm (y,z))).1,
        galoisRepresentation F K W σ (E (E.symm (y,z))).2) at h
      rw [E.apply_symm_apply] at h
      exact h.symm
    change (B).map D.returnMap ≫ E.symm _ =
      galoisRepresentation F K T σ ((B).map D.returnMap ≫ E.symm (y,z))
    rw [he, galoisRepresentation_naturality]
  · intro x
    change b (E.symm (E (a x))) = _
    rw [E.symm_apply_apply]
    exact mul_pullback K f D.returnMap _ D.returnMap_comp x
  · intro w
    change E (a (b (E.symm w))) = _
    have h : a (b (E.symm w)) = (n * n) • E.symm w :=
      mul_pullback K D.returnMap f _ D.comp_returnMap _
    rw [h, ← natCast_zsmul, E.map_smul, E.apply_symm_apply, natCast_zsmul]

end TorusIndex
end Langlands.Endoscopy.Weighted

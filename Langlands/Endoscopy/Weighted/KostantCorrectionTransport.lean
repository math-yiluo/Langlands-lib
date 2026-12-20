import Langlands.Endoscopy.Weighted.KostantCorrectionRankOne
import Langlands.Endoscopy.Weighted.KostantCorrectionWords
import Langlands.Ngo.CameralWeylValues

/-! # Transport of the Cartan point and of the torus factors -/

noncomputable section
universe u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Endoscopy.Weighted.KostantTransition

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1000000
set_option maxRecDepth 4096

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (hc : GoodCharacteristic k p.base)



theorem reflected_character (a : p.base.support) (χ : characterLattice p.torus) :
    RootPairing.weylGroup.ofIdx p.rootDatum a • χ = (𝟙 p.torus - p.rootDatum.root a ≫ p.rootDatum.coroot a) ≫ χ := by
  change p.rootDatum.reflection a χ = characterAut (latticeReflectionIso (p.rootDatum.root a)
    (p.rootDatum.coroot a) (pairing_two a)) χ
  rw [characterAut_latticeReflectionIso, ← p.isRootDatum.1, RootPairing.reflection_apply]
  rfl

theorem translated_value {z z' : RegularCartan p} (w : p.rootDatum.weylGroup)
    (h : z'.x = z.x.comp (toralAction k p.rootDatum w)) (i : p.rootIndex) :
    z'.value i = z.value (w.val.indexEquiv i) := by
  apply Units.ext
  change z'.x (toralLinear k (p.rootDatum.root i)) = z.x (toralLinear k _)
  rw [h, AlgHom.comp_apply, toralAction_linear, RootPairing.Equiv.root_indexEquiv_eq_smul]
  rfl

theorem vector_eq {z z' : RegularCartan p} (h : z.x = z'.x) : z.vector = z'.vector := by
  have he := IsToralTangent.eq_of_isSplitTorus p.isSplitTorus (h ▸ z.tangent : IsToralTangent z.ξ z'.x)
    z'.tangent
  exact congrArg (toralVector p) he

include hc in
theorem simple_translate (a : p.base.support) (z : RegularCartan p) :
    ∃ z' : RegularCartan p, z'.x = z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)) ∧
      adjoint G k ((cartanCoroot p a (z.value a) ≫ p.inclusion.hom.hom) * r.simpleLift a)
        z'.vector = z.vector := by
  let σ := latticeReflectionIso (p.rootDatum.root a) (p.rootDatum.coroot a) (pairing_two a)
  let ζ := Lie.targetMap (CommGroupScheme.groupHom σ.inv) k z.ξ
  have ht : IsToralTangent ζ (z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a))) := by
    intro χ
    rw [AlgHom.comp_apply, toralAction_linear, reflected_character, z.tangent, Lie.characterValue_comp]
    rfl
  have hr (i : p.rootIndex) : (z.x.comp (toralAction k p.rootDatum (RootPairing.weylGroup.ofIdx p.rootDatum a)))
      (toralLinear k (p.rootDatum.root i)) ≠ 0 := by
    rw [AlgHom.comp_apply, toralAction_linear]
    change z.x (toralLinear k ((RootPairing.weylGroup.ofIdx p.rootDatum a).val • p.rootDatum.root i)) ≠ 0
    rw [← RootPairing.Equiv.root_indexEquiv_eq_smul]
    exact z.regular _
  refine ⟨⟨ζ, _, ht, hr⟩, rfl, ?_⟩
  have he : toralVector p ζ = adjoint G k (r.simpleLift a)⁻¹ (toralVector p z.ξ) := by
    rw [simple_eq r a hc, ← G.constantPoint_inv]
    exact CameralValues.toralVector_targetMap (normalizes r a).inv z.ξ
  change adjoint G k _ (toralVector p ζ) = toralVector p z.ξ
  rw [he, ← Module.End.mul_apply, ← map_mul, mul_assoc, mul_inv_cancel, mul_one,
    toralVector_fixed]

private theorem reflected_coroot (a : p.base.support) (i : p.rootIndex) :
    p.rootDatum.coroot i ≫ (𝟙 p.torus - p.rootDatum.root a ≫ p.rootDatum.coroot a) =
      p.rootDatum.coroot (p.rootDatum.reflectionPerm a i) := by
  rw [Preadditive.comp_sub, Category.comp_id, ← Category.assoc,
    eq_gmEndEquiv_zsmul k (p.rootDatum.coroot i ≫ p.rootDatum.root a),
    Preadditive.zsmul_comp, Category.id_comp, ← latticePairing_apply, ← p.isRootDatum.1,
    RootPairing.coroot_reflectionPerm, RootPairing.coreflection_apply_coroot]
  rfl

include hc in
private theorem conjugate_coroot (a : p.base.support) (i : p.rootIndex) (t : kˣ) :
    r.simpleLift a * (cartanCoroot p i t ≫ p.inclusion.hom.hom) * (r.simpleLift a)⁻¹ =
      cartanCoroot p (p.rootDatum.reflectionPerm a i) t ≫ p.inclusion.hom.hom := by
  rw [simple_eq r a hc, (normalizes r a).conj_comp]
  unfold cartanCoroot
  rw [← comp_groupHom_comp, latticeReflectionIso_hom, reflected_coroot]

include hc in
private theorem word_conjugate (L : List p.base.support) (i : p.rootIndex) (t : kˣ) :
    (L.map r.simpleLift).prod * (cartanCoroot p i t ≫ p.inclusion.hom.hom) =
      (cartanCoroot p ((simpleWord p L).val.indexEquiv i) t ≫ p.inclusion.hom.hom) *
        (L.map r.simpleLift).prod := by
  induction L with
  | nil => simp [simpleWord]
  | cons a L ih =>
    have he : (simpleWord p (a :: L)).val.indexEquiv =
        p.rootDatum.reflectionPerm a * (simpleWord p L).val.indexEquiv := by
      rw [show simpleWord p (a :: L) = RootPairing.weylGroup.ofIdx p.rootDatum a * simpleWord p L by simp [simpleWord]]
      exact (RootPairing.Equiv.indexHom p.rootDatum).map_mul _ _
    rw [List.map_cons, List.prod_cons, mul_assoc, ih, ← mul_assoc,
      mul_inv_eq_iff_eq_mul.mp (conjugate_coroot r hc a _ _), he, Equiv.Perm.mul_apply, mul_assoc]

include hc in
theorem correction_step (L : List p.base.support) (a : p.base.support)
    (ha : p.base.IsPos ((simpleWord p L).val.indexEquiv a))
    (z z' : RegularCartan p) (he : z'.x = z.x.comp (toralAction k p.rootDatum (simpleWord p L))) :
    r.correction z (simpleWord p (L ++ [a])) (L ++ [a]) =
      r.correction z (simpleWord p L) L *
        ((cartanCoroot p a (z'.value a) ≫ p.inclusion.hom.hom) * r.simpleLift a) := by
  obtain ⟨hn, hs⟩ := roots_step p (simpleWord p L) a ha
  rw [KostantRootMaps.correction, KostantRootMaps.correction, List.map_append, List.prod_append,
    List.map_singleton, List.prod_singleton, ← mul_assoc, ← mul_assoc, mul_assoc _ _
      (cartanCoroot p a (z'.value a) ≫ p.inclusion.hom.hom), word_conjugate r hc,
    ← mul_assoc, translated_value _ he, word_snoc, cartanCorrection, cartanCorrection, hs,
    Finset.prod_insert hn, mul_comm (cartanCoroot _ _ _), MonObj.mul_comp]

end Langlands.Endoscopy.Weighted.KostantTransition

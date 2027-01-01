import Langlands.Global.WeilLocalFactorsStatement

/-! # Localization of the adelic Weil comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5500
set_option maxHeartbeats 2000000
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NumberField TensorProduct

namespace Langlands.Global.AdelicWeilRestriction
open Langlands.GroupScheme AdelicGroupPoints AdelicFunctoriality

universe u
variable (F L : Type u) [Field F] [NumberField F] [Field L] [NumberField L] [Algebra F L]

private def tensorAt (q : Place L) :
    L ⊗[F] (placeCompletion F (restrictPlace F L q)) →ₐ[L] placeCompletion L q := by
  letI : Algebra F (placeCompletion L q) :=
    ((algebraMap L (placeCompletion L q)).comp (algebraMap F L)).toAlgebra
  letI : IsScalarTower F L (placeCompletion L q) := IsScalarTower.of_algebraMap_eq fun _ => rfl
  exact Algebra.TensorProduct.lift (Algebra.ofId L (placeCompletion L q))
    { placeCompletionExtension F L q with commutes' := placeCompletionExtension_algebraMap F L q }
    (fun _ _ => Commute.all _ _)

private theorem tensorAt_comp (q : Place L) :
    (tensorAt F L q).comp
      (Algebra.TensorProduct.lTensor (S := L) L (adeleProjection F (restrictPlace F L q))) =
      (adeleProjection L q).comp (numberFieldAdeleTensorMap F L) := by
  apply AlgHom.ext
  intro z
  induction z with
  | tmul a b =>
    rw [AlgHom.comp_apply, AlgHom.comp_apply, numberFieldAdeleTensorMap_tmul, map_mul,
      AlgHom.commutes]
    cases q <;> rfl
  | add z t hz ht => simp only [map_add, hz, ht]

variable {G : GroupScheme (Spec (CommRingCat.of L))} [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {W : GroupScheme (Spec (CommRingCat.of F))}
  (w : W ≅ AffineWeil.groupScheme F L G)

private theorem localize (q : Place L) (x : AdelicGroupPoints F (AffineWeil.groupScheme F L G)) :
    G.affinePointMap (CommAlgCat.ofHom (tensorAt F L q))
      (AffineWeil.pointsEquiv F L G (placeCompletion F (restrictPlace F L q))
        (atPlace F _ (restrictPlace F L q) x)) =
      atPlace L G q (adelicPointsEquiv F L G x) := by
  let a := adeleProjection F (restrictPlace F L q)
  change G.affinePointMap _ (AffineWeil.pointsEquiv F L G _
    ((AffineWeil.groupScheme F L G).affinePointMap (CommAlgCat.ofHom a) x)) =
    G.affinePointMap (CommAlgCat.ofHom (adeleProjection L q))
      (adelicPointsEquiv F L G x)
  rw [AffineWeil.pointsEquiv_naturality, adelicPointsEquiv_apply]
  change ((G.affinePointMap (CommAlgCat.ofHom (tensorAt F L q))).comp
    (G.affinePointMap (CommAlgCat.ofHom (Algebra.TensorProduct.lTensor (S := L) L a))))
    (AffineWeil.pointsEquiv F L G (Adeles F) x) =
    ((G.affinePointMap (CommAlgCat.ofHom (adeleProjection L q))).comp
      (G.affinePointMap (CommAlgCat.ofHom (numberFieldAdeleTensorMap F L))))
      (AffineWeil.pointsEquiv F L G (Adeles F) x)
  rw [← G.affinePointMap_comp, ← G.affinePointMap_comp]
  congr 2
  exact CommAlgCat.hom_ext (tensorAt_comp F L q)

private theorem atPlace_congr (q : Place L) {x y : AdelicGroupPoints F W}
    (h : atPlace F W (restrictPlace F L q) x = atPlace F W (restrictPlace F L q) y) :
    atPlace L G q (ambientEquiv F L w x) = atPlace L G q (ambientEquiv F L w y) := by
  rw [ambientEquiv_apply, ambientEquiv_apply, ← localize, ← localize, atPlace_map,
    atPlace_map, h]

theorem weilLocalFactors : WeilLocalFactorsStatement.{u} := by
  intro F L _ _ _ _ _ G _ _ W _ w p q hq
  subst p
  let p := restrictPlace F L q
  let e := ambientEquiv F L w
  let i := localInclusion F L w p q
  let r := localProjection F L w p q
  have insert (g : PlaceGroupPoints L G q) : e (ofPlace F W p (i g)) = ofPlace L G q g := by
    apply ext_atPlace L G
    intro v
    by_cases hv : restrictPlace F L v = p
    · have h : atPlace F W (restrictPlace F L v) (ofPlace F W p (i g)) =
          atPlace F W (restrictPlace F L v) (e.symm (ofPlace L G q g)) := by
        rw [hv, atPlace_ofPlace_same]
        rfl
      exact (atPlace_congr F L w v h).trans
        (congrArg (atPlace L G v) (e.apply_symm_apply _))
    · have h : atPlace F W (restrictPlace F L v) (ofPlace F W p (i g)) =
          atPlace F W (restrictPlace F L v) 1 := by
        rw [atPlace_ofPlace_of_ne _ _ _ _ hv, map_one]
      have h' := atPlace_congr F L w v h
      rw [map_one, map_one] at h'
      exact h'.trans (atPlace_ofPlace_of_ne _ _ _ _ (fun he => hv (by rw [he])) _).symm
  refine ⟨fun x => atPlace_congr F L w q (atPlace_ofPlace_same F W p _), insert, ?_⟩
  intro k g
  change (i (r k))⁻¹ * k * i g = i g * ((i (r k))⁻¹ * k)
  apply (isClosedEmbedding_ofPlace F W p).injective
  apply e.injective
  simp only [map_mul, map_inv, insert]
  apply ext_atPlace L G
  intro v
  simp only [map_mul, map_inv]
  by_cases hv : v = q
  · subst v
    rw [atPlace_ofPlace_same, atPlace_ofPlace_same]
    change (r k)⁻¹ * r k * g = g * ((r k)⁻¹ * r k)
    simp
  · rw [atPlace_ofPlace_of_ne _ _ q v hv, atPlace_ofPlace_of_ne _ _ q v hv]
    simp

end Langlands.Global.AdelicWeilRestriction

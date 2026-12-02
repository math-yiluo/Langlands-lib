import Langlands.AbelianScheme.CurveAbelDifferenceSmoothStatement
import Langlands.AbelianScheme.CurveAbelDifferenceBaseChange
import Langlands.AbelianScheme.CurveAbelDifferenceDivisors
import Langlands.AlgebraicGeometry.TangentSmoothness
import Mathlib.AlgebraicGeometry.Morphisms.LocalFlatDescent
import Mathlib.FieldTheory.AlgebraicClosure

/-! # Smoothness and surjectivity of the Abel difference map -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory
open CategoryTheory.CartesianMonoidalCategory AlgebraicGeometry Scheme Opposite
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.TangentSmoothness

namespace Langlands.AbelianScheme

set_option backward.isDefEq.respectTransparency false

section Tangents

open CurveAbelDifference

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c]
  {J : Over (Spec (.of k))} (r : (picardFunctorDegree c 0).obj.RepresentableBy J)
  {d : ℕ} {H : Over (Spec (.of k))} (e : (hilbertPresheaf c d).RepresentableBy H)

private theorem homEquiv_comp_curveAbelDifferenceMap
    {T : Over (Spec (.of k))} (x : T ⟶ H ⊗ H) :
    r.homEquiv (x ≫ curveAbelDifferenceMap c r e) =
      (toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
        (picardSubfunctorDegree c 0).toFunctor).app (.op T)
          (curveDivisorDifference c (e.homEquiv (x ≫ fst H H)) (e.homEquiv (x ≫ snd H H))) := by
  have hx : lift (e.homEquiv.symm (e.homEquiv (x ≫ fst H H)))
      (e.homEquiv.symm (e.homEquiv (x ≫ snd H H))) = x := by
    apply CartesianMonoidalCategory.hom_ext <;>
      simp only [lift_fst, lift_snd, Equiv.symm_apply_apply]
  apply (r.homEquiv.symm).injective
  rw [Equiv.symm_apply_apply]
  exact (congrArg (fun a : T ⟶ H ⊗ H ↦ a ≫ curveAbelDifferenceMap c r e) hx).symm.trans
    (lift_comp_curveAbelDifferenceMap c r e
      (e.homEquiv (x ≫ fst H H)) (e.homEquiv (x ≫ snd H H)))

private theorem tangentSurjectiveAt_curveAbelDifferenceMap [IsSepClosed k]
    [GeometricallyIntegral c]
    (hd : let : C.Over (Spec (.of k)) := ⟨c⟩
      2 * arithmeticGenus k C - 1 ≤ d)
    {x : Spec (.of k) ⟶ (H ⊗ H).left} (hx : Picard.IsRationalPoint (H ⊗ H).hom x) :
    IsTangentSurjectiveAt (H ⊗ H).hom J.hom (curveAbelDifferenceMap c r e).left x := by
  intro t ht
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := ‹GeometricallyIntegral c›
  let α := curveAbelDifferenceMap c r e
  let x₀ : fieldTest k ⟶ H ⊗ H := Over.homMk x (hx.trans (fieldTest_hom k).symm)
  let tε : Picard.dualNumberTest k ⟶ J := Over.homMk t ht.1
  let D := e.homEquiv (x₀ ≫ fst H H)
  let E := e.homEquiv (x₀ ≫ snd H H)
  let E' := (hilbertPresheaf c d).map (dualNumberTestπ k).op E
  have hE : (hilbertPresheaf c d).map (dualNumberTestι k).op E' = E := by
    change (hilbertPresheaf c d).map (dualNumberTestι k).op
      ((hilbertPresheaf c d).map (dualNumberTestπ k).op E) = E
    rw [← CategoryTheory.Functor.map_comp_apply, ← op_comp, dualNumberTestι_comp_π, op_id]
    exact CategoryTheory.Functor.map_id_apply _ _ _
  have htx : dualNumberTestι k ≫ tε = x₀ ≫ α := by
    apply Over.OverMorphism.ext
    exact ht.2
  have : Subsingleton (fieldTest k).left := inferInstanceAs (Subsingleton (PrimeSpectrum k))
  have : Subsingleton (Picard.dualNumberTest k).left :=
    (Scheme.Hom.surjective (Picard.dualNumberAugmentation k)).subsingleton
  let η := toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
    (picardSubfunctorDegree c 0).toFunctor
  obtain ⟨L, hL⟩ := (bijective_toSheafify_app_picardSubfunctorDegree_zero (X := C)
    (Picard.dualNumberTest k) (IsLocalRing.closedPoint (DualNumber k))).2 (r.homEquiv tε)
  change (picardSubfunctorDegree c 0).toFunctor.obj (.op (Picard.dualNumberTest k)) at L
  change η.app (.op (Picard.dualNumberTest k)) L = r.homEquiv tε at hL
  have hred' : η.app (.op (fieldTest k))
      ((picardSubfunctorDegree c 0).toFunctor.map (dualNumberTestι k).op L) =
      η.app (.op (fieldTest k)) (curveDivisorDifference c D E) := by
    rw [NatTrans.naturality_apply η, hL]
    change (picardFunctorDegree c 0).obj.map (dualNumberTestι k).op (r.homEquiv tε) = _
    rw [← r.homEquiv_comp, htx]
    exact homEquiv_comp_curveAbelDifferenceMap c r e x₀
  have hred := (bijective_toSheafify_app_picardSubfunctorDegree_zero (X := C)
    (fieldTest k) (IsLocalRing.closedPoint k)).1 hred'
  let Lclass : (pullback c (Picard.dualNumberTest k).hom).Pic := L.1
  have hClass : Pic.map (baseChangeMap c (dualNumberTestι k)) Lclass =
      abelClass c D * (abelClass c E)⁻¹ := congrArg Subtype.val hred
  let M := Lclass * abelClass c E'
  have hM : Pic.map (baseChangeMap c (dualNumberTestι k)) M = abelClass c D := by
    change Pic.map (baseChangeMap c (dualNumberTestι k)) (Lclass * abelClass c E') = abelClass c D
    rw [← Pic.mapHom_apply, map_mul, Pic.mapHom_apply, Pic.mapHom_apply, hClass,
      pic_map_abelClass, hE, inv_mul_cancel_right]
  obtain ⟨D', hD, hD'⟩ := exists_hilbertLift c hd D M hM
  let sε := lift (e.homEquiv.symm D') (e.homEquiv.symm E')
  have hs₀ : dualNumberTestι k ≫ sε = x₀ := by
    apply CartesianMonoidalCategory.hom_ext
    · apply e.homEquiv.injective
      rw [Category.assoc, lift_fst, e.homEquiv_comp, Equiv.apply_symm_apply, hD]
    · apply e.homEquiv.injective
      rw [Category.assoc, lift_snd, e.homEquiv_comp, Equiv.apply_symm_apply, hE]
  have hsα : sε ≫ α = tε := by
    apply r.homEquiv.injective
    rw [lift_comp_curveAbelDifferenceMap, Equiv.apply_symm_apply, ← hL]
    apply congrArg (η.app (.op (Picard.dualNumberTest k)))
    apply Subtype.ext
    change abelClass c D' * (abelClass c E')⁻¹ = Lclass
    simp only [hD', M, mul_inv_cancel_right]
  exact ⟨sε.left, ⟨Over.w sε, congrArg (fun z ↦ z.left) hs₀⟩,
    congrArg (fun z ↦ z.left) hsα⟩

private theorem smooth_surjective_curveAbelDifferenceMap_of_isAlgClosed [IsAlgClosed k]
    [GeometricallyIntegral c]
    (hd : let : C.Over (Spec (.of k)) := ⟨c⟩
      2 * arithmeticGenus k C - 1 ≤ d) :
    Smooth (curveAbelDifferenceMap c r e).left ∧
      Surjective (curveAbelDifferenceMap c r e).left := by
  let : C.Over (Spec (.of k)) := ⟨c⟩
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : GeometricallyIntegral (C ↘ Spec (.of k)) := ‹GeometricallyIntegral c›
  let α := curveAbelDifferenceMap c r e
  have : SmoothOfRelativeDimension d H.hom :=
    smoothOfRelativeDimension_of_representableBy_hilbertPresheaf c
      (isRepresentable_hilbertPresheaf_curve c) d H e
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d H.hom
  obtain ⟨hProper, hInt⟩ :=
    isProper_and_geometricallyIntegral_of_representableBy_hilbertPresheaf_curve c d H e
  have : Smooth (H ⊗ H).hom := by
    change Smooth (pullback.fst H.hom H.hom ≫ H.hom)
    infer_instance
  have : IsProper (H ⊗ H).hom := by
    change IsProper (pullback.fst H.hom H.hom ≫ H.hom)
    infer_instance
  have : IsProper J.hom := isProper_of_representableBy_picardFunctorDegree (X := C) 0 J r
  have : IsProper (α.left ≫ J.hom) := (Over.w α).symm ▸ ‹IsProper (H ⊗ H).hom›
  have : IsProper α.left := IsProper.of_comp α.left J.hom
  have : IsLocallyNoetherian J.left := LocallyOfFiniteType.isLocallyNoetherian J.hom
  have : LocallyOfFinitePresentation α.left := inferInstance
  have hSmooth : Smooth α.left := by
    have := LocallyOfFiniteType.jacobsonSpace (H ⊗ H).hom
    rw [← Scheme.Hom.smoothLocus_eq_top_iff, ← TopologicalSpace.Opens.coe_eq_univ,
      ← not_ne_iff, ← Set.nonempty_compl]
    intro h
    obtain ⟨z, hz, hzc⟩ :=
      nonempty_inter_closedPoints h α.left.smoothLocus.2.isClosed_compl.isLocallyClosed
    obtain ⟨x, hx⟩ := Scheme.Hom.exists_fieldPoints_base_eq_of_isClosed (k := k) (H ⊗ H).hom hzc
    have hx₀ : Picard.IsRationalPoint (H ⊗ H).hom x.1 := by
      rw [Picard.IsRationalPoint, x.2, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
    have hs := mem_smoothLocus_of_isTangentSurjectiveAt α.left (Over.w α) hx₀
      (tangentSurjectiveAt_curveAbelDifferenceMap c r e hd hx₀)
    apply hz
    change z ∈ α.left.smoothLocus
    simpa only [Subsingleton.elim (IsLocalRing.closedPoint k) (default : Spec (.of k)), hx]
      using hs
  have : GeometricallyIntegral J.hom :=
    geometricallyIntegral_of_representableBy_picardFunctorDegree (X := C) 0 J r
  have : IsIntegral J.left := GeometricallyIntegral.isIntegral_of_subsingleton J.hom
  have : IsIntegral H.left := GeometricallyIntegral.isIntegral_of_subsingleton H.hom
  obtain ⟨y⟩ : Nonempty H.left := inferInstance
  have hclopen : IsClopen (Set.range α.left) :=
    ⟨α.left.isClosedMap.isClosed_range, α.left.isOpenMap.isOpen_range⟩
  exact ⟨hSmooth, ⟨Set.range_eq_univ.mp (hclopen.eq_univ
    ⟨_, (lift (𝟙 H) (𝟙 H)).left y, rfl⟩)⟩⟩

end Tangents

private theorem isPullback_slice_baseChange {S S' : Scheme.{u}} (b : S' ⟶ S)
    {U V : Over S} (f : U ⟶ V) :
    IsPullback (pullback.fst U.hom b) ((Over.pullback b).map f).left f.left
      (pullback.fst V.hom b) := by
  refine IsPullback.of_bot ?_ ?_ (IsPullback.of_hasPullback V.hom b)
  · rw [show ((Over.pullback b).map f).left ≫ pullback.snd V.hom b =
        pullback.snd U.hom b from Over.w ((Over.pullback b).map f), Over.w f]
    exact IsPullback.of_hasPullback U.hom b
  · exact (pullback.lift_fst (pullback.fst U.hom b ≫ f.left) (pullback.snd U.hom b) _).symm

/-- The Abel difference map of a smooth proper geometrically connected curve is smooth
and surjective in degrees at least twice the arithmetic genus minus one. -/
theorem curveAbelDifferenceSmooth : CurveAbelDifferenceSmoothStatement.{u} := by
  intro k _ C c _ _ _ J r
  let K := AlgebraicClosure k
  let b : Spec (.of K) ⟶ Spec (.of k) := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let C' := pullback c b
  let c' : C' ⟶ Spec (.of K) := pullback.snd c b
  let : C.Over (Spec (.of k)) := ⟨c⟩
  let : C'.Over (Spec (.of K)) := ⟨c'⟩
  have : SmoothOfRelativeDimension 1 (C ↘ Spec (.of k)) := ‹SmoothOfRelativeDimension 1 c›
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  have : Smooth c := SmoothOfRelativeDimension.smooth 1 c
  have : GeometricallyIntegral c := .of_smooth_of_geometricallyConnected c
  obtain ⟨hc'S, hc'P, hc'I, -⟩ :=
    smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_pullback_snd c K
  have : SmoothOfRelativeDimension 1 c' := hc'S
  have : IsProper c' := hc'P
  have : GeometricallyIntegral c' := hc'I
  have : SmoothOfRelativeDimension 1 (C' ↘ Spec (.of K)) := hc'S
  have : IsProper (C' ↘ Spec (.of K)) := hc'P
  refine ⟨2 * arithmeticGenus k C - 1, fun d hd H e ↦ ?_⟩
  have hdeg : 2 * arithmeticGenus K C' - 1 ≤ d := by
    have hg : arithmeticGenus K C' = arithmeticGenus k C :=
      arithmeticGenus_pullback (k := k) (X := C) K
    rwa [hg]
  obtain ⟨rK, eK, hcomp⟩ := exists_curveAbelDifferenceMap_baseChange (k := k) (K := K)
    (C := C) (C' := C')
    (pullback.fst c b) (IsPullback.of_hasPullback c b) r e
  obtain ⟨hs, hsu⟩ := smooth_surjective_curveAbelDifferenceMap_of_isAlgClosed c' rK eK hdeg
  let α := curveAbelDifferenceMap c r e
  let β := (Over.pullback b).map α
  let γ := CartesianMonoidalCategory.prodComparison (Over.pullback b) H H
  have : IsIso γ := inferInstanceAs
    (IsIso (CartesianMonoidalCategory.prodComparison (Over.pullback b) H H))
  have : IsIso γ.left := (Over.forget _).map_isIso γ
  have hβ : γ.left ≫ (curveAbelDifferenceMap c' rK eK).left = β.left :=
    congrArg (fun z ↦ z.left) hcomp
  have hsb : Smooth β.left := by rw [← hβ]; infer_instance
  have hsub : Surjective β.left := by rw [← hβ]; infer_instance
  have : Surjective b := ⟨fun y ↦ ⟨IsLocalRing.closedPoint K, Subsingleton.elim _ _⟩⟩
  have : Flat b := (HasRingHomProperty.Spec_iff (P := @Flat)).2
    (RingHom.Flat.of_isField (Field.toIsField k) (algebraMap k K))
  have : QuasiCompact b := inferInstanceAs
    (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k K))))
  have hsq := isPullback_slice_baseChange b α
  let Q : MorphismProperty Scheme.{u} := @Surjective ⊓ @Flat ⊓ @QuasiCompact
  have hQ : Q (pullback.fst J.hom b) := ⟨⟨inferInstance, inferInstance⟩, inferInstance⟩
  refine ⟨MorphismProperty.of_isPullback_of_descendsAlong (P := @Smooth) (Q := Q)
    hsq.flip hQ hsb, ?_⟩
  constructor
  intro j
  obtain ⟨j', rfl⟩ := Scheme.Hom.surjective (pullback.fst J.hom b) j
  obtain ⟨x, hx⟩ := hsub.surj j'
  refine ⟨pullback.fst (H ⊗ H).hom b x, ?_⟩
  rw [← Scheme.Hom.comp_apply, hsq.w, Scheme.Hom.comp_apply]
  exact congrArg (fun z ↦ pullback.fst J.hom b z) hx

end Langlands.AbelianScheme

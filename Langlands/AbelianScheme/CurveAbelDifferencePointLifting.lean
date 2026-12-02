/-
The first proof adapts `exists_abelClass_eq` from
`WeilConjectures.AlgebraicGeometry.Picard.Jacobian` at commit
`a25955cde4f85f67bef3149a6efc3efe20c22132`. Copyright (c) 2026 Claude.
Released under Apache 2.0 as described in `licenses/WeilConjectures/LICENSE`.

Modified in Langlands-lib, 2 December 2026, to allow every degree at least the genus.
-/
import Langlands.AbelianScheme.CurveAbelDifference

/-! # Lifting points of the Abel difference map over separably closed fields -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open AlgebraicGeometry.Scheme (GlobalSectionsBijective)
open scoped AlgebraicGeometry.Scheme.Modules

namespace Langlands.AbelianScheme.CurveAbelDifferencePointLifting

variable {k : Type u} [Field k] {C : Scheme.{u}} (c : C ⟶ Spec (.of k))
  [SmoothOfRelativeDimension 1 c] [IsProper c]

/-- Riemann–Roch gives an effective representative for every class of degree at least the
arithmetic genus, over any field extension. -/
theorem exists_abelClass_eq_of_genus_le [GeometricallyIntegral c] {d : ℕ}
    (hd : @Scheme.arithmeticGenus k _ C ⟨c⟩ ≤ d) (K : Type u) [Field K] [Algebra k K]
    (L : (picardSubfunctorDegree c d).toFunctor.obj
      (.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))) :
    ∃ D : (hilbertPresheaf c d).obj (.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))))),
      abelClass c D = L.1 := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Cₖ := pullback c t
  let cₖ : Cₖ ⟶ Spec (.of K) := pullback.snd c t
  let : C.Over (Spec (.of k)) := ⟨c⟩
  let : Cₖ.Over (Spec (.of K)) := ⟨cₖ⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  obtain ⟨hSmooth, hProper, hIntegral, hDomain⟩ :=
    smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_pullback_snd c K
  have : SmoothOfRelativeDimension 1 (Cₖ ↘ Spec (.of K)) := hSmooth
  have : IsProper (Cₖ ↘ Spec (.of K)) := hProper
  have : GeometricallyIntegral (Cₖ ↘ Spec (.of K)) := hIntegral
  have : IsIntegral Cₖ := hDomain
  have : GlobalSectionsBijective K Cₖ := .of_geometricallyIntegral
  let A : Cₖ.Pic := L.1
  let M : Cₖ.Modules := (fromSkeleton _).obj A.val
  have : SheafOfModules.IsInvertible M := A.isInvertible
  have : Scheme.Modules.IsInvertible M := .of_sheafOfModules _
  have hDegree : M.degree K = (d : ℤ) := by
    have h := L.2 K (𝟙 (Over.mk t))
    rw [picardFibreDegree, baseChangeMap_id] at h
    change Scheme.Modules.degree K ((fromSkeleton Cₖ.Modules).obj
      (Scheme.Pic.map (𝟙 Cₖ) A).val) = (d : ℤ) at h
    rwa [Scheme.Pic.map_id] at h
  have hGenus : Scheme.arithmeticGenus K Cₖ = Scheme.arithmeticGenus k C :=
    Scheme.arithmeticGenus_pullback (k := k) K
  have hEuler := Scheme.Modules.eulerChar_eq_degree_add (k := K) M
  rw [hDegree, hGenus, Scheme.Modules.eulerChar_eq_finrankH_zero_sub_finrankH_one] at hEuler
  have hSections : 0 < M.finrankH K 0 := by omega
  have : Nontrivial (M.H 0) := Module.nontrivial_of_finrank_pos (R := K) hSections
  obtain ⟨s, hs⟩ := Scheme.Modules.exists_ne_zero_of_nontrivial_H_zero M
  have := Scheme.Modules.IsInvertible.sheafOfModules_isInvertible (𝟙_ Cₖ.Modules)
  let I := Scheme.Modules.Hom.zeroLocus s
  have hI : I.IsInvertible := (Scheme.Modules.Hom.isLocallyPrincipal_zeroLocus s).isInvertible
    fun h ↦ hs ((Scheme.Modules.Hom.zeroLocus_eq_bot_iff s).mp h)
  have := hI.isInvertible_dual_toModules
  obtain ⟨i⟩ := Scheme.Modules.Hom.nonempty_iso_dual_toModules_tensorObj s hI
  have hFinite : IsFinite (I.subschemeι ≫ cₖ) := hI.isFinite_subschemeι_comp (k := K)
  have hFlat : Flat (I.subschemeι ≫ cₖ) := inferInstance
  have hPresented : LocallyOfFinitePresentation (I.subschemeι ≫ cₖ) := inferInstance
  have hRank : (I.subschemeι ≫ cₖ).finrankΓ = d := by
    have h := hI.degree_dual_toModules (k := K)
    rw [← Scheme.Modules.degree_congr K (i ≪≫ ρ_ _), hDegree] at h
    exact_mod_cast h.symm
  let D : (hilbertPresheaf c d).obj (.op (Over.mk t)) :=
    ⟨I, hFinite, hFlat, hPresented, fun x ↦
      (Scheme.Hom.finrank_eq_fiberDegree (I.subschemeι ≫ cₖ) x).trans
        ((fiberDegree_eq_finrankΓ _ x).trans hRank)⟩
  exact ⟨D, Scheme.Pic.eq_iff_nonempty_iso.mpr ⟨abelClassIso c D ≪≫ (i ≪≫ ρ_ _).symm⟩⟩

/-- Every degree-zero Picard point over a separably closed field is represented by a class on
that fibre. This is the one-point-base comparison after changing the ground field. -/
theorem toSheafify_app_surjective_of_isSepClosed [GeometricallyIntegral c]
    (K : Type u) [Field K] [Algebra k K] [IsSepClosed K] :
    Function.Surjective ((toSheafify (Scheme.fppfTopology.over (Spec (.of k)))
      (picardSubfunctorDegree c 0).toFunctor).app
        (.op (Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))))) := by
  let t := Spec.map (CommRingCat.ofHom (algebraMap k K))
  let Cₖ := pullback c t
  let cₖ : Cₖ ⟶ Spec (.of K) := pullback.snd c t
  let : C.Over (Spec (.of k)) := ⟨c⟩
  let : Cₖ.Over (Spec (.of K)) := ⟨cₖ⟩
  have : IsProper (C ↘ Spec (.of k)) := ‹IsProper c›
  obtain ⟨hSmooth, hProper, hIntegral, _⟩ :=
    smoothOfRelativeDimension_and_isProper_and_geometricallyIntegral_pullback_snd c K
  have : SmoothOfRelativeDimension 1 (Cₖ ↘ Spec (.of K)) := hSmooth
  have : IsProper (Cₖ ↘ Spec (.of K)) := hProper
  have : GeometricallyIntegral (Cₖ ↘ Spec (.of K)) := hIntegral
  have : Smooth (C ↘ Spec (.of k)) := SmoothOfRelativeDimension.smooth 1 c
  have hPullback : IsPullback (pullback.fst c t) (Cₖ ↘ Spec (.of K)) (C ↘ Spec (.of k)) t :=
    .of_hasPullback c t
  let U := Over.mk (𝟙 (Spec (.of K)))
  have hU : (Over.map t).obj U = Over.mk t := by
    change Over.mk (𝟙 _ ≫ t) = Over.mk t
    rw [Category.id_comp]
  change Function.Surjective ((toSheafify _ (picardSubfunctorDegree c 0).toFunctor).app
    (.op (Over.mk t)))
  rw [← hU]
  let before := (picardSubfunctorDegreeIsoOfIsPullback (pullback.fst c t) hPullback 0).app (.op U)
  let after := (picardFunctorDegreeIsoOfIsPullback (pullback.fst c t) hPullback 0).app (.op U)
  have : Subsingleton U.left := inferInstanceAs (Subsingleton (Spec (.of K)))
  obtain ⟨x⟩ : Nonempty U.left := inferInstanceAs (Nonempty (Spec (.of K)))
  intro y
  obtain ⟨b, hb⟩ := (bijective_toSheafify_app_picardSubfunctorDegree_zero (X := Cₖ) U x).2
    (after.hom y)
  let a := before.inv b
  refine ⟨a, after.toEquiv.injective ?_⟩
  have h := NatTrans.congr_app
    (whiskerLeft_toSheafify_picardFunctorDegreeIsoOfIsPullback_hom
      (pullback.fst c t) hPullback 0) (.op U)
  have h' := ConcreteCategory.congr_hom h a
  change after.hom ((toSheafify _ (picardSubfunctorDegree c 0).toFunctor).app _ a) =
    (toSheafify _ (picardSubfunctorDegree cₖ 0).toFunctor).app _ (before.hom a) at h'
  have ha : before.hom a = b := before.toEquiv.apply_symm_apply b
  exact h'.trans (ha ▸ hb)

/-- Over a separably closed field every point of the degree-zero Picard scheme lifts to a pair
of degree-`d` divisors once `d` is at least the genus. -/
theorem surjective_abelDifferenceMap_points_of_isSepClosed [GeometricallyIntegral c]
    {d : ℕ} (hd : @Scheme.arithmeticGenus k _ C ⟨c⟩ ≤ d) {H J : Over (Spec (.of k))}
    (e : (hilbertPresheaf c d).RepresentableBy H) (r : (picardFunctorDegree c 0).obj.RepresentableBy J)
    (K : Type u) [Field K] [Algebra k K] [IsSepClosed K]
    (j : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J) :
    ∃ w : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ H ⊗ H,
      w ≫ curveAbelDifferenceMap c r e = j := by
  let T := Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K)))
  obtain ⟨L, hL⟩ := toSheafify_app_surjective_of_isSepClosed c K (r.homEquiv j)
  have hH := (isProper_and_geometricallyIntegral_of_representableBy_hilbertPresheaf_curve c d H e).2
  have hHdim := smoothOfRelativeDimension_of_representableBy_hilbertPresheaf c
    (isRepresentable_hilbertPresheaf_curve c) d H e
  have : Smooth H.hom := SmoothOfRelativeDimension.smooth d H.hom
  let Hₖ := pullback H.hom T.hom
  let p : Hₖ ⟶ Spec (.of K) := pullback.snd H.hom T.hom
  have : Smooth p := inferInstanceAs (Smooth (pullback.snd H.hom T.hom))
  have : GeometricallyIntegral p :=
    MorphismProperty.of_isPullback (IsPullback.of_hasPullback H.hom T.hom) hH
  have : IsIntegral Hₖ := GeometricallyIntegral.isIntegral_of_subsingleton p
  obtain ⟨x⟩ := Scheme.Hom.nonempty_fieldPoints (k := K) p
  have hx : x.1 ≫ p = 𝟙 _ := by
    rw [x.2, Algebra.algebraMap_self, CommRingCat.ofHom_id, Spec.map_id]
  let v : T ⟶ H := Over.homMk (x.1 ≫ pullback.fst H.hom T.hom) (by
    rw [Category.assoc, pullback.condition, ← Category.assoc, hx]
    exact Category.id_comp T.hom)
  let E := e.homEquiv v
  let A : (pullback c T.hom).Pic := L.1
  let M : (picardSubfunctorDegree c d).toFunctor.obj (.op T) :=
    ⟨A * abelClass c E, fun K' _ _ s ↦ by
      have hA : picardFibreDegree c A s = 0 := L.2 K' s
      rw [picardFibreDegree_mul, hA, zero_add, abelClass_mem c E K' s]⟩
  obtain ⟨D, hD⟩ := exists_abelClass_eq_of_genus_le c hd K M
  refine ⟨lift (e.homEquiv.symm D) (e.homEquiv.symm E), ?_⟩
  rw [lift_comp_curveAbelDifferenceMap]
  have hDifference : curveDivisorDifference c D E = L := Subtype.ext (by
    change abelClass c D * (abelClass c E)⁻¹ = L.1
    rw [hD]
    change (A * abelClass c E) * (abelClass c E)⁻¹ = A
    rw [mul_assoc, mul_inv_cancel, mul_one])
  rw [hDifference, hL, Equiv.symm_apply_apply]

end Langlands.AbelianScheme.CurveAbelDifferencePointLifting

namespace Langlands.AbelianScheme

/-- In degree at least the genus, every point of the degree-zero Picard scheme over a separably
closed field lifts through the Abel difference map. The map to the ground field is induced by the
given Picard point. -/
def CurveAbelDifferencePointLiftingStatement : Prop :=
  ∀ (k : Type u) [Field k] (C : Scheme.{u}) (c : C ⟶ Spec (.of k))
    [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
    (d : ℕ), @Scheme.arithmeticGenus k _ C ⟨c⟩ ≤ d →
    ∀ (H J : Over (Spec (.of k))) (e : (hilbertPresheaf c d).RepresentableBy H)
      (r : (picardFunctorDegree c 0).obj.RepresentableBy J)
      (K : Type u) [Field K] [IsSepClosed K] (j : Spec (.of K) ⟶ J.left),
      ∃ w : Spec (.of K) ⟶ (H ⊗ H).left, w ≫ (curveAbelDifferenceMap c r e).left = j

/-- Point lifting for the Abel difference map, expressed on underlying scheme maps. -/
theorem curveAbelDifferencePointLifting : CurveAbelDifferencePointLiftingStatement.{u} := by
  intro k _ C c _ _ _ d hd H J e r K _ _ j
  let φ := Spec.preimage (j ≫ J.hom)
  let : Algebra k K := φ.hom.toAlgebra
  let j' : Over.mk (Spec.map (CommRingCat.ofHom (algebraMap k K))) ⟶ J :=
    Over.homMk j (Spec.map_preimage (j ≫ J.hom)).symm
  obtain ⟨w, hw⟩ := CurveAbelDifferencePointLifting.surjective_abelDifferenceMap_points_of_isSepClosed
    c hd e r K j'
  exact ⟨w.left, congrArg CommaMorphism.left hw⟩

/-- For degree at least the genus, the Abel difference map is surjective on scheme points. -/
theorem surjective_curveAbelDifferenceMap_of_genus_le {k : Type u} [Field k] {C : Scheme.{u}}
    (c : C ⟶ Spec (.of k)) [SmoothOfRelativeDimension 1 c] [IsProper c] [GeometricallyIntegral c]
    {d : ℕ} (hd : @Scheme.arithmeticGenus k _ C ⟨c⟩ ≤ d) {H J : Over (Spec (.of k))}
    (e : (hilbertPresheaf c d).RepresentableBy H) (r : (picardFunctorDegree c 0).obj.RepresentableBy J) :
    Surjective (curveAbelDifferenceMap c r e).left := by
  refine ⟨fun y ↦ ?_⟩
  let F := J.left.residueField y
  let K := SeparableClosure F
  let s := Spec.map (CommRingCat.ofHom (algebraMap F K))
  obtain ⟨w, hw⟩ := curveAbelDifferencePointLifting k C c d hd H J e r K
    (s ≫ J.left.fromSpecResidueField y)
  let x : Spec (.of K) := IsLocalRing.closedPoint K
  exact ⟨w x, by
    rw [← Scheme.Hom.comp_apply, hw, Scheme.Hom.comp_apply, Scheme.fromSpecResidueField_apply]⟩

end Langlands.AbelianScheme

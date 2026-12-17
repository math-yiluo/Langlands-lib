import Langlands.Ngo.Counting.CompactModelCount
import WeilConjectures.TraceFormula.Main
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.UpperLowerStar.AbsoluteFrobeniusNaturality

noncomputable section

open CategoryTheory Limits MonoidalCategory Endofunctor AlgebraicGeometry
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing
open scoped CategoryTheory.Obj CategoryTheory.Functor

namespace Langlands.Ngo.Counting

universe u

set_option maxHeartbeats 1200000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding hasRightDualPoint

namespace ModelCount

noncomputable local instance (priority := 30000) smallDerived {X : Scheme.{u}}
    (R : Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) [MonObj R] [IsCommMonObj R] :
    HasDerivedCategory.{u + 1} (CategoryTheory.Mod (Sheaf (Scheme.ProEt.topology X) Ab.{u + 1}) R) :=
  HasDerivedCategory.ofIsGrothendieckAbelian.{u + 1, u + 1, u + 2} _

section Trivialization

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k] [Finite k]

open Scheme

attribute [local instance 30000] CondensedRing.monoidal_upperStar

private lemma trivialization_unit
    (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
    {Y : Scheme.{u}} (f : Y ⟶ Y) (κ : (f)^*[Ab.{u + 1}] ≅ 𝟭 _)
    [NatTrans.IsMonoidal κ.hom]
    (hκ : κ.hom.app (condensedRingObj Λ Y) = condensedPullbackHom Λ f) :
    (upperStarIsoIdOfIsoId Λ f κ hκ).hom.app (𝟙_ _) = (Functor.Monoidal.εIso (f)^*⟦Λ⟧).inv := by
  apply ((CondensedRing.upperStarLowerStarAdjunction Λ f).homEquiv (𝟙_ _) (𝟙_ _)).injective
  ext1
  rw [homEquiv_εIso_inv_hom, ← conjugateEquiv_id_app,
    conjugateEquiv_upperStarIsoIdOfIsoId_hom_app_hom, conjugateEquiv_id_app]
  change (ProEtale.upperStarLowerStarAdjunction Ab.{u + 1} f).homEquiv _ _
    (κ.hom.app (condensedRingObj Λ Y)) = _
  rw [hκ, Adjunction.homEquiv_unit]
  exact unitAlgHom_comp_map_condensedPullbackHom Λ f

private lemma frobenius_unit (X : Over (Spec (.of k))) (N : ℕ) :
    (upperStarFrobeniusIso ℓ X N).hom.app (𝟙_ _) =
      (Functor.Monoidal.εIso ((frobeniusIterate (overFrobenius X) N).left)^*⟦
        Profinite.padicAlgClRingObj ℓ⟧).inv := by
  rw [upperStarFrobeniusIso_eq, upperStarEqToIso_trans_hom_app,
    CondensedRing.upperStarIterateFrobeniusIso, trivialization_unit]
  exact eqToHom_comp_upperStar_εIso_inv ℓ (frobeniusIterate_overFrobenius_left X N) _

private lemma derived_frobenius_unit (X : Over (Spec (.of k))) (N : ℕ) :
    (leftDerivedUpperStarFrobeniusIso ℓ X N).hom.app (𝟙_ _) =
      (leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ)
        (frobeniusIterate (overFrobenius X) N).left).hom := by
  rw [leftDerivedUpperStarUnitIso_hom_eq, ← frobenius_unit ℓ X N,
    ← Functor.mapHomotopyCategorySingleHom_id]
  exact Functor.leftDerivedFunctorIdIso_hom_app_Qh_obj (upperStarFrobeniusIso ℓ X N) (𝟙_ _)

end Trivialization

section Units

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X Y : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [IsSeparated X.hom] [LocallyOfFiniteType Y.hom] [QuasiCompact Y.hom] [IsSeparated Y.hom]

open WeilBoundedConstructible

private def pullUnit {Φ : X ⟶ X} {Ψ : Y ⟶ Y} {f : X ⟶ Y} (h : Φ ≫ f = f ≫ Ψ) :
    (weilUpperStar ℓ Φ Ψ f h).obj (unit ℓ Ψ) ≅ unit ℓ Φ := by
  refine IsoAlgebra.isoMk (Functor.Monoidal.εIso (boundedConstructibleUpperStar
    (Profinite.padicAlgClRingObj ℓ) ℓ f)).symm ?_
  rw [← IsoAlgebra.str_hom, ← IsoAlgebra.str_hom, weilUpperStar_obj_str_hom,
    weilUpperStarComparison_hom_app]
  simp only [unit, IsoAlgebra.mk_str, IsoAlgebra.mk_carrier, Iso.symm_hom, Category.assoc]
  rw [← cancel_epi ((boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ Φ f).hom.app
    (𝟙_ _)), boundedConstructibleUpperStarComp_hom_app_unit, Iso.hom_inv_id_app_assoc]
  exact (eqToHom_comp_upperStarComp_hom_app_unit (ℓ := ℓ) f Ψ h _).symm

open Scheme

private lemma cast_unit {S T : Scheme.{u}} {f g : S ⟶ T} (e : f = g)
    (h : L((f)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj (𝟙_ _) =
      L((g)^*⟦Profinite.padicAlgClRingObj ℓ⟧).obj (𝟙_ _)) :
    eqToHom h ≫ (leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ) g).hom =
      (leftDerivedUpperStarUnitIso (Profinite.padicAlgClRingObj ℓ) f).hom := by
  subst e
  rw [eqToHom_refl, Category.id_comp]

variable [Finite k] (Ω : Type u) [Field Ω] [Algebra k Ω]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

private def baseUnit (g : X ⟶ X) (n : ℕ) :
    (weilGeometricBaseChange Ω ℓ X n g).obj (unit ℓ g) ≅
      unit ℓ (baseChangeModelFrobenius Ω X n g) := by
  let Λ := Profinite.padicAlgClRingObj ℓ
  let π := geometricBaseChangeProj (Ω := Ω) X
  let Φ := baseChangeModelFrobenius Ω X n g
  let u : (geometricBaseChangeUpperStar Ω ℓ X).obj (𝟙_ _) ≅ 𝟙_ _ :=
    ObjectProperty.isoMk _ (leftDerivedUpperStarUnitIso Λ π)
  refine IsoAlgebra.isoMk u ?_
  rw [← IsoAlgebra.str_hom, ← IsoAlgebra.str_hom, weilGeometricBaseChange_obj_str,
    Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom]
  apply ObjectProperty.hom_ext
  simp only [unit, IsoAlgebra.mk_str, IsoAlgebra.mk_carrier, Iso.symm_hom,
    ObjectProperty.FullSubcategory.comp_hom, boundedConstructibleUpperStar_map_hom,
    geometricBaseChangeUpperStar_map_hom, weilGeometricBaseChangeComparison_hom_app_hom,
    leftDerivedUpperStarModelFrobeniusComparison_hom_app,
    leftDerivedUpperStarModelFrobeniusIso_hom_app]
  change L((Φ.left)^*⟦Λ⟧).map (leftDerivedUpperStarUnitIso Λ π).hom ≫
      (leftDerivedUpperStarUnitIso Λ Φ.left).hom =
    (((leftDerivedUpperStarComp Λ Φ.left π).inv.app (𝟙_ _) ≫
      eqToHom (congrArg (fun t : ((geometricBaseChange k Ω).obj X).left ⟶ X.left ↦
        L((t)^*⟦Λ⟧).obj (𝟙_ _)) (modelFrobenius_left_comp_proj' X n g)) ≫
      (leftDerivedUpperStarComp Λ π
        (g.left ≫ (frobeniusIterate (overFrobenius X) n).left)).hom.app (𝟙_ _) ≫
      L((π)^*⟦Λ⟧).map ((leftDerivedUpperStarComp Λ g.left
        (frobeniusIterate (overFrobenius X) n).left).hom.app (𝟙_ _) ≫
        L((g.left)^*⟦Λ⟧).map ((leftDerivedUpperStarFrobeniusIso ℓ X n).hom.app (𝟙_ _)))) ≫
      L((π)^*⟦Λ⟧).map (leftDerivedUpperStarUnitIso Λ g.left).hom) ≫
      (leftDerivedUpperStarUnitIso Λ π).hom
  rw [← cancel_epi ((leftDerivedUpperStarComp Λ Φ.left π).hom.app (𝟙_ _)),
    leftDerivedUpperStarComp_hom_app_unit]
  simp only [Category.assoc]
  rw [Iso.hom_inv_id_app_assoc, derived_frobenius_unit ℓ X n, ← Functor.map_comp_assoc,
    Category.assoc, leftDerivedUpperStarComp_hom_app_unit, leftDerivedUpperStarComp_hom_app_unit]
  exact (cast_unit ℓ (modelFrobenius_left_comp_proj' (Ω := Ω) X n g) _).symm

end Units

section Proper

variable (ℓ : ℕ) [Fact ℓ.Prime] {k : Type u} [Field k]
  [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
  {X : Over (Spec (.of k))} [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]

open WeilBoundedConstructible

private lemma pow_unit (e : X ≅ X) :
    (weilUnit ℓ e).powSucc ℓ 0 = unit ℓ (e.pow 1).hom := by
  unfold WeilBoundedConstructible.powSucc
  have h := e.powSuccStr_symm_hom_eq_inv
    (fun g ↦ boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g)
    (fun f g ↦ boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g)
    (fun g ↦ Functor.Monoidal.εIso (boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ g))
    (boundedConstructibleUpperStarComp_hom_app_unit ℓ) 0
  simp only [weilUnit, unit, IsoAlgebra.mk_carrier, IsoAlgebra.mk_str]
  exact congrArg (IsoAlgebra.mk (𝟙_ _)) (Iso.ext h)

private lemma trace_congr [IsSepClosed k] {Φ : X ⟶ X} [IsFinite Φ.left]
    [IsUniversalHomeomorphism Φ.left] {K L : WeilBoundedConstructible ℓ Φ} (i : K ≅ L) :
    trace K.compactFrobenius = trace L.compactFrobenius :=
  WeilBoundedConstructible.trace_frobenius_congr ((weilCompactCohomology ℓ Φ).mapIso i)

variable [Finite k]

omit [Fact (ringChar k).Prime] in
private lemma point_square (X : Over (Spec (.of k))) :
    let y : frobeniusFixedPoints (Iso.refl (point k)) 1 := default
    IsPullback (𝟙 ((geometricBaseChange k (AlgebraicClosure k)).obj X)) (toPoint _)
      ((geometricBaseChange k (AlgebraicClosure k)).map (toPoint X))
      (geometricBaseChangePoint y.1 y.2.1) := by
  intro y
  let Z := (geometricBaseChange k (AlgebraicClosure k)).obj (point k)
  have hz : IsIso Z.hom := by
    change IsIso (pullback.snd (𝟙 _) _)
    infer_instance
  have h : Subsingleton ((geometricBaseChange k (AlgebraicClosure k)).obj X ⟶ Z) :=
    ⟨fun a b ↦ Over.OverMorphism.ext (by rw [← cancel_mono Z.hom, Over.w, Over.w])⟩
  let b : point (AlgebraicClosure k) ⟶ Z := geometricBaseChangePoint y.1 y.2.1
  have hb : IsIso b := ⟨toPoint Z, toPoint_ext _ _, by
    ext1
    rw [← cancel_mono Z.hom, Over.w, Over.w]⟩
  exact IsPullback.of_horiz_isIso (g := b) ⟨h.elim _ _⟩

variable [Fact (ringChar (AlgebraicClosure k)).Prime] [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]

private lemma proper_count {X : Over (Spec (.of k))} [IsProper X.hom] (e : X ≅ X)
    (he : ∃ m > 0, e.pow m = Iso.refl X) :
    End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) X 1 e.hom)).compactFrobenius) =
      (Nat.card (frobeniusFixedPoints e 1) : _) := by
  let y : frobeniusFixedPoints (Iso.refl (point k)) (0 + 1) := default
  let i := 𝟙 ((geometricBaseChange k (AlgebraicClosure k)).obj X)
  let Φ := baseChangeModelFrobenius (AlgebraicClosure k) X (0 + 1) (e.pow (0 + 1)).hom
  have hi : Φ ≫ i = i ≫ Φ := by simp [i]
  have : IsProper (toPoint X).left := by rw [toPoint_left]; infer_instance
  have h := homologyUnitEndRingHom_weilStalkTraceAlternatingSum_weilLowerShriek ℓ
    (eX := e) (eY := Iso.refl (point k)) (f := toPoint X) (toPoint_ext _ _)
    (n := 0) y hi (point_square X) (weilUnit ℓ e)
  rw [pow_unit] at h
  have h' := h.trans (trace_congr ℓ (((weilUpperStar ℓ Φ Φ i hi).mapIso
    (baseUnit ℓ (AlgebraicClosure k) (e.pow 1).hom 1)) ≪≫ pullUnit ℓ hi))
  have hcount := congrArg (homologyUnitEndRingHom ℓ (point (AlgebraicClosure k)))
    (weilPointCount ℓ e he 1)
  rw [map_natCast] at hcount
  have hc : End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) X 1
      (e.pow 1).hom)).compactFrobenius) = (Nat.card (frobeniusFixedPoints e 1) : _) :=
    (congrArg End.of h'.symm).trans hcount
  rwa [Iso.pow_one] at hc

end Proper

section Compactification

variable {k : Type u} [Field k] {X Y : Over (Spec (.of k))}

private lemma restrict_order {e : X ≅ X} {d : Y ≅ Y} {i : X ⟶ Y} [Mono i.left]
    (hi : e.hom ≫ i = i ≫ d.hom) (hd : ∃ m > 0, d.pow m = Iso.refl Y) :
    ∃ m > 0, e.pow m = Iso.refl X := by
  obtain ⟨_ | n, hn, h⟩ := hd
  · exact (lt_irrefl _ hn).elim
  obtain ⟨r, hr⟩ := exists_pow_eq_refl_of_mono d hi ⟨n, h⟩
  exact ⟨r + 1, r.succ_pos, hr⟩

private lemma image_lift {e : X ≅ X} {d : Y ≅ Y} {f : X ⟶ Y}
    (hf : e.hom ≫ f = f ≫ d.hom) {Z : Over (Spec (.of k))}
    (i : Z ⟶ Y) [IsClosedImmersion i.left] (hi : i.left.ker = f.left.ker) :
    ∃ b : Z ⟶ Z, b ≫ i = i ≫ d.hom := by
  have hker : i.left.ker ≤ (i ≫ d.hom).left.ker := by
    rw [Over.comp_left, Scheme.Hom.ker_comp, hi, ← Scheme.Hom.ker_comp, ← Over.comp_left,
      ← hf, Over.comp_left]
    exact Scheme.Hom.le_ker_comp _ _
  let b := IsClosedImmersion.lift i.left (i ≫ d.hom).left hker
  have hb : b ≫ i.left = (i ≫ d.hom).left := IsClosedImmersion.lift_fac _ _ _
  exact ⟨Over.homMk b (by rw [← Over.w i, ← Category.assoc, hb, Over.w, Over.w]),
    Over.OverMorphism.ext hb⟩

private lemma image_iso {e : X ≅ X} {d : Y ≅ Y} {f : X ⟶ Y}
    (hf : e.hom ≫ f = f ≫ d.hom) {Z : Over (Spec (.of k))}
    (i : Z ⟶ Y) [IsClosedImmersion i.left] (hi : i.left.ker = f.left.ker) :
    ∃ b : Z ≅ Z, b.hom ≫ i = i ≫ d.hom := by
  obtain ⟨a, ha⟩ := image_lift hf i hi
  have hf' : e.symm.hom ≫ f = f ≫ d.symm.hom := by
    rw [Iso.symm_hom, Iso.symm_hom, Iso.inv_comp_eq, ← Category.assoc, hf,
      Category.assoc, Iso.hom_inv_id, Category.comp_id]
  obtain ⟨b, hb⟩ := image_lift hf' i hi
  have : Mono i := (Over.forget _).mono_of_mono_map (f := i) (inferInstanceAs (Mono i.left))
  refine ⟨⟨a, b, ?_, ?_⟩, ha⟩
  · rw [← cancel_mono i, Category.assoc, hb, ← Category.assoc, ha]
    simp
  · rw [← cancel_mono i, Category.assoc, ha, ← Category.assoc, hb]
    simp

open scoped Fin.NatCast

private lemma orbit_step (e : X ≅ X) {m : ℕ} [NeZero m] (hm : e.pow m = Iso.refl X)
    (i : Fin m) : e.hom ≫ (e.pow i.val).hom = (e.pow (i + 1).val).hom := by
  have h : e.hom ≫ (e.pow i.val).hom = (e.pow (i.val + 1)).hom := by
    rw [Iso.pow_hom_eq_pow, Iso.pow_hom_eq_pow, pow_succ, End.mul_asHom]
  rw [h]
  by_cases hlt : i.val + 1 < m
  · rw [Fin.val_add_one_of_lt' hlt]
  · have heq : i.val + 1 = m := by omega
    have hi : i + 1 = 0 := by
      simpa using congrArg (Nat.cast : ℕ → Fin m) heq
    rw [heq, hm, hi, Fin.val_zero, Iso.pow_zero]

private lemma orbit_immersion [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (e : X ≅ X) (he : ∃ m > 0, e.pow m = Iso.refl X) :
    ∃ (Y : Over (Spec (.of k))) (d : Y ≅ Y) (f : X ⟶ Y), IsProper Y.hom ∧ IsImmersion f.left ∧
      e.hom ≫ f = f ≫ d.hom ∧ ∃ m > 0, d.pow m = Iso.refl Y := by
  obtain ⟨m, hm, he⟩ := he
  have : NeZero m := ⟨hm.ne'⟩
  let c := NagataCompactification X.hom
  let B := Over.mk c.g
  let j : X ⟶ B := Over.homMk c.i c.comm.symm
  let F : Fin m → Over (Spec (.of k)) := fun _ ↦ B
  have hp : ∀ i, IsProper (F i).hom := fun _ ↦ c.isProper
  let d : (∏ᶜ F) ≅ (∏ᶜ F) :=
    { hom := Pi.lift (fun i ↦ Pi.π F (i + 1))
      inv := Pi.lift (fun i ↦ Pi.π F (i - 1))
      hom_inv_id := by
        apply Pi.hom_ext
        intro i
        simp
        rw [sub_add_cancel]
      inv_hom_id := by
        apply Pi.hom_ext
        intro i
        simp
        rw [add_sub_cancel_right] }
  have hd (i : Fin m) : d.hom ≫ Pi.π F i = Pi.π F (i + 1) := by simp [d]
  let f : X ⟶ ∏ᶜ F := Pi.lift (fun i ↦ (e.pow i.val).hom ≫ j)
  have hf (i : Fin m) : f ≫ Pi.π F i = (e.pow i.val).hom ≫ j := by simp [f]
  refine ⟨_, d, f, @isProper_pi_hom _ _ _ F _ hp, ?_, ?_, m, hm, Iso.ext ?_⟩
  · have : IsImmersion (f.left ≫ (Pi.π F 0).left) := by
      rw [← Over.comp_left, hf, Fin.val_zero, Iso.pow_zero, Iso.refl_hom, Category.id_comp]
      change IsImmersion c.i
      infer_instance
    exact IsImmersion.of_comp _ (Pi.π F 0).left
  · apply Pi.hom_ext
    intro i
    rw [Category.assoc, hf, Category.assoc, hd, hf, ← Category.assoc, orbit_step e he]
  · have hpow (n : ℕ) (i : Fin m) : (d.pow n).hom ≫ Pi.π F i = Pi.π F (i + (n : Fin m)) := by
      induction n generalizing i with
      | zero => rw [Iso.pow_zero, Iso.refl_hom, Category.id_comp, Nat.cast_zero, add_zero]
      | succ n ih =>
        rw [Iso.pow_succ, Iso.trans_hom, Category.assoc, hd, ih, Nat.cast_succ,
          add_assoc, add_comm (1 : Fin m)]
    apply Pi.hom_ext
    intro i
    rw [hpow, Fin.natCast_self, add_zero, Iso.refl_hom, Category.id_comp]

private lemma stable_open [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    [IsSeparated X.hom] (e : X ≅ X) (he : ∃ m > 0, e.pow m = Iso.refl X) :
    ∃ (Z : Over (Spec (.of k))) (b : Z ≅ Z) (j : X ⟶ Z), IsProper Z.hom ∧
      IsOpenImmersion j.left ∧ e.hom ≫ j = j ≫ b.hom ∧ ∃ m > 0, b.pow m = Iso.refl Z := by
  obtain ⟨Y, d, f, hY, hfi, hf, hd⟩ := orbit_immersion e he
  have : QuasiCompact (f.left ≫ Y.hom) := by rw [Over.w]; infer_instance
  have : QuasiCompact f.left := QuasiCompact.of_comp _ Y.hom
  let Z := Over.mk (f.left.imageι ≫ Y.hom)
  let i : Z ⟶ Y := Over.homMk f.left.imageι rfl
  have : IsClosedImmersion i.left := inferInstanceAs (IsClosedImmersion f.left.imageι)
  have hi : i.left.ker = f.left.ker := Scheme.IdealSheafData.ker_subschemeι _
  obtain ⟨b, hb⟩ := image_iso hf i hi
  let j : X ⟶ Z := Over.homMk f.left.toImage (by
    change f.left.toImage ≫ f.left.imageι ≫ Y.hom = _
    rw [← Category.assoc, Scheme.Hom.toImage_imageι, Over.w])
  have hj : j ≫ i = f := Over.OverMorphism.ext f.left.toImage_imageι
  refine ⟨Z, b, j, inferInstanceAs (IsProper (f.left.imageι ≫ Y.hom)),
    inferInstanceAs (IsOpenImmersion f.left.toImage), ?_, restrict_order hb hd⟩
  apply Over.OverMorphism.ext
  rw [← cancel_mono i.left, ← Over.comp_left, ← Over.comp_left, Category.assoc, hj,
    Category.assoc, hb, ← Category.assoc, hj, hf]

end Compactification

section UnitAdditivity

open WeilBoundedConstructible

set_option maxHeartbeats 150000 in
private lemma unit_add (ℓ : ℕ) [Fact ℓ.Prime] {K : Type u} [Field K] [IsSepClosed K]
    [Fact (ringChar K).Prime] [Fact (ringChar K ≠ ℓ)]
    {X U Z : Over (Spec (.of K))}
    [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]
    [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    {Φ : X ⟶ X} {ΦU : U ⟶ U} {ΦZ : Z ⟶ Z}
    [IsFinite Φ.left] [IsUniversalHomeomorphism Φ.left]
    [IsFinite ΦU.left] [IsUniversalHomeomorphism ΦU.left]
    [IsFinite ΦZ.left] [IsUniversalHomeomorphism ΦZ.left]
    {j : U ⟶ X} [IsOpenImmersion j.left] {i : Z ⟶ X} [IsClosedImmersion i.left]
    (hj : ΦU ≫ j = j ≫ Φ) (hi : ΦZ ≫ i = i ≫ Φ)
    (hc : IsCompl (Set.range j.left.base) (Set.range i.left.base)) :
    End.of (trace (unit ℓ Φ).compactFrobenius) =
      End.of (trace (unit ℓ ΦU).compactFrobenius) + End.of (trace (unit ℓ ΦZ).compactFrobenius) := by
  have h := trace_compactFrobenius_eq_add hc hj hi (unit ℓ Φ)
  have h' := congrArg₂ (· + ·) (trace_congr ℓ (pullUnit ℓ hj)) (trace_congr ℓ (pullUnit ℓ hi))
  exact congrArg End.of (h.trans h')

end UnitAdditivity

section Additivity

variable {k : Type u} [Field k] [Finite k] {X U Z : Over (Spec (.of k))}
  {d : X ≅ X} {e : U ≅ U} {b : Z ≅ Z}

private lemma fixed_card {j : U ⟶ X} [Mono j.left] (hj : e.hom ≫ j = j ≫ d.hom)
    (P : Set (frobeniusFixedPoints d 1))
    (hP : ∀ x, x ∈ P ↔ ∃ u : Spec (.of (AlgebraicClosure k)) ⟶ U.left, u ≫ j.left = x.1) :
    Nat.card P = Nat.card (frobeniusFixedPoints e 1) := by
  let g : frobeniusFixedPoints e 1 → P := fun v ↦
    ⟨frobeniusFixedPointsMap e d hj 0 v, (hP _).2 ⟨v.1, rfl⟩⟩
  symm
  refine Nat.card_congr (Equiv.ofBijective g ⟨?_, ?_⟩)
  · intro v w h
    exact Subtype.ext ((cancel_mono j.left).1 (congrArg (fun x : P ↦ x.1.1) h))
  · rintro ⟨x, hx⟩
    obtain ⟨u, hu⟩ := (hP x).1 hx
    obtain ⟨v, hv⟩ := exists_frobeniusFixedPointsMap_eq d hj (n := 0) x u hu
    exact ⟨v, Subtype.ext hv⟩

private lemma card_add [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
    {j : U ⟶ X} [IsOpenImmersion j.left] {i : Z ⟶ X} [IsClosedImmersion i.left]
    (hj : e.hom ≫ j = j ≫ d.hom) (hi : b.hom ≫ i = i ≫ d.hom)
    (hc : IsCompl (Set.range j.left.base) (Set.range i.left.base))
    (hd : ∃ m > 0, d.pow m = Iso.refl X) :
    Nat.card (frobeniusFixedPoints d 1) =
      Nat.card (frobeniusFixedPoints e 1) + Nat.card (frobeniusFixedPoints b 1) := by
  classical
  obtain ⟨_ | n, hn, hd⟩ := hd
  · exact (lt_irrefl _ hn).elim
  have : Finite (frobeniusFixedPoints d 1) :=
    finite_frobeniusFixedPoints_of_pow_eq_refl d ⟨n, hd⟩ 0
  let P : Set (frobeniusFixedPoints d 1) := {x | x.1.base default ∈ Set.range j.left.base}
  rw [← Nat.card_congr (Equiv.Set.sumCompl P), Nat.card_sum]
  refine congrArg₂ (· + ·) (fixed_card hj P ?_) (fixed_card hi Pᶜ ?_)
  · intro x
    refine ⟨fun hx ↦ ⟨IsOpenImmersion.lift j.left x.1 ?_, IsOpenImmersion.lift_fac _ _ _⟩, ?_⟩
    · rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a default]
    · rintro ⟨u, hu⟩
      exact ⟨u.base default, by rw [← hu]; rfl⟩
  · intro x
    have hr : x.1.base default ∈ Set.range i.left.base ↔ x ∈ Pᶜ := by
      rw [← hc.compl_eq]
      rfl
    rw [← hr]
    refine ⟨fun hx ↦ ⟨IsClosedImmersion.lift i.left x.1 ?_, IsClosedImmersion.lift_fac _ _ _⟩, ?_⟩
    · rw [Scheme.IdealSheafData.le_ker_iff_range_subset_support, Scheme.Hom.support_ker,
        i.left.isClosedMap.isClosed_range.closure_eq]
      rintro _ ⟨a, rfl⟩
      rwa [Subsingleton.elim a default]
    · rintro ⟨z, hz⟩
      exact ⟨z.base default, by rw [← hz]; rfl⟩

open WeilBoundedConstructible

variable (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar (AlgebraicClosure k)).Prime]
  [Fact (ringChar (AlgebraicClosure k) ≠ ℓ)]
  [LocallyOfFiniteType U.hom] [QuasiCompact U.hom] [IsSeparated U.hom]

set_option maxHeartbeats 150000 in
private lemma trace_add [LocallyOfFiniteType X.hom] [QuasiCompact X.hom] [IsSeparated X.hom]
    [LocallyOfFiniteType Z.hom] [QuasiCompact Z.hom] [IsSeparated Z.hom]
    {j : U ⟶ X} [IsOpenImmersion j.left] {i : Z ⟶ X} [IsClosedImmersion i.left]
    (hj : e.hom ≫ j = j ≫ d.hom) (hi : b.hom ≫ i = i ≫ d.hom)
    (hc : IsCompl (Set.range j.left.base) (Set.range i.left.base)) :
    End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) X 1 d.hom)).compactFrobenius) =
      End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) U 1 e.hom)).compactFrobenius) +
      End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) Z 1 b.hom)).compactFrobenius) := by
  let G := geometricBaseChange k (AlgebraicClosure k)
  have sj := isPullback_geometricBaseChange_map_left (Ω := AlgebraicClosure k) j
  have si := isPullback_geometricBaseChange_map_left (Ω := AlgebraicClosure k) i
  have : IsOpenImmersion (G.map j).left := MorphismProperty.of_isPullback sj.flip inferInstance
  have : IsClosedImmersion (G.map i).left := MorphismProperty.of_isPullback si.flip inferInstance
  have hG : IsCompl (Set.range (G.map j).left.base) (Set.range (G.map i).left.base) := by
    have hj' : Set.range (G.map j).left.base =
        (geometricBaseChangeProj (Ω := AlgebraicClosure k) X).base ⁻¹' Set.range j.left.base :=
      Scheme.range_snd_of_isPullback sj.flip
    have hi' : Set.range (G.map i).left.base =
        (geometricBaseChangeProj (Ω := AlgebraicClosure k) X).base ⁻¹' Set.range i.left.base :=
      Scheme.range_snd_of_isPullback si.flip
    rw [hj', hi', ← hc.compl_eq, Set.preimage_compl]
    exact isCompl_compl
  have hj' := baseChangeModelFrobenius_comp_map (Ω := AlgebraicClosure k) 1 hj
  have hi' := baseChangeModelFrobenius_comp_map (Ω := AlgebraicClosure k) 1 hi
  exact unit_add ℓ hj' hi' hG

set_option maxHeartbeats 150000 in
private lemma model_count [Fact (ringChar k).Prime] [Fact (ringChar k ≠ ℓ)]
    (e : U ≅ U) (he : ∃ m > 0, e.pow m = Iso.refl U) :
    End.of (trace (unit ℓ (baseChangeModelFrobenius (AlgebraicClosure k) U 1 e.hom)).compactFrobenius) =
      (Nat.card (frobeniusFixedPoints e 1) : _) := by
  obtain ⟨X, d, j, hX, hjo, hj, hd⟩ := stable_open e he
  have hi := reducedComplIso_hom_comp_reducedComplι hj
  have hb := restrict_order hi hd
  have : IsProper (reducedCompl j).hom := by
    rw [← Over.w (reducedComplι j)]
    infer_instance
  have h := trace_add ℓ hj hi (isCompl_range_reducedComplι j)
  rw [proper_count ℓ d hd, proper_count ℓ _ hb, card_add hj hi (isCompl_range_reducedComplι j) hd,
    Nat.cast_add] at h
  exact add_right_cancel h.symm

end Additivity

section GradedTrace

variable (ℓ : ℕ) [Fact ℓ.Prime] (Ω : Type u) [Field Ω] [IsSepClosed Ω]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

set_option maxHeartbeats 250000 in
private lemma trace_graded (Q : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧)
    [HasRightDual Q] (v : Q ⟶ Q) :
    End.of (trace v) = padicAlgClUnitEndRingHom ℓ (point Ω)
      (∑ᶠ i : ℤ, (i.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
        ((gradedHom ℓ Ω (-i)).map v.hom).hom) := by
  let I := (boundedConstructible
    (condensedRingObj (Profinite.padicAlgClRingObj ℓ) (point Ω).left)).ι
  let D : ShiftDecomposition (𝟙_ (DerivedCategory (PointMod ℓ Ω))) (I.obj Q) :=
    (nonempty_shiftDecomposition_point ℓ Ω Q).some.map I
  let _ := DerivedCategory.braidedCategory' (PointMod ℓ Ω)
  let _ : HasRightDual (I.obj Q) :=
    @HasRightDual.mk _ _ _ _ (I.obj (Qᘁ)) (ExactPairing.map I Q (Qᘁ))
  let s := Finset.univ.image D.deg
  have hs (j : D.ι) : D.deg j ∈ s := by simp [s]
  have (n : ℤ) : FiniteDimensional (PadicAlgCl ℓ) ((gradedHom ℓ Ω n).obj (I.obj Q)) :=
    D.finiteDimensional_obj (gradedHom ℓ Ω n)
  have htrace : trace (I.map v) = I.map (trace v) := by
    have h := I.trace_eq_unitEndRingHom_trace v (I.map v) (Iso.refl _) (by simp)
    change trace (I.map v) = 𝟙 _ ≫ I.map (trace v) ≫ 𝟙 _ at h
    simpa only [Category.id_comp, Category.comp_id] using h
  apply End.ext
  apply I.map_injective
  change I.map (trace v) = _
  rw [← htrace, trace_eq_pointScalar_sum ℓ Ω D s hs]
  change (pointScalar ℓ Ω _).asHom = (pointScalar ℓ Ω _).asHom
  congr 2
  let t := fun n : ℤ ↦ (n.negOnePow : ℤ) • LinearMap.trace (PadicAlgCl ℓ) _
    ((gradedHom ℓ Ω n).map (I.map v)).hom
  have hsup : Function.support t ⊆ (s : Set ℤ) := by
    intro n hn
    by_contra h
    have : Subsingleton ((gradedHom ℓ Ω n).obj (I.obj Q)) :=
      D.subsingleton_obj (gradedHom ℓ Ω n) fun j ↦
        have := subsingleton_hom_shiftedUnit ℓ Ω n (D.deg j) (fun e ↦ h (e ▸ hs j))
        inferInstanceAs (Subsingleton (shiftedUnit ℓ Ω n ⟶ shiftedUnit ℓ Ω (D.deg j)))
    apply hn
    dsimp only [t]
    rw [LinearMap.trace_eq_zero_of_subsingleton, smul_zero]
  refine (finsum_eq_sum_of_support_subset t hsup).symm.trans ?_
  refine finsum_eq_of_bijective (Equiv.neg ℤ) (Equiv.neg ℤ).bijective fun n ↦ ?_
  rw [Equiv.neg_apply, Int.negOnePow_neg, neg_neg]
  rfl

private lemma trace_compact {Y : Over (Spec (.of Ω))} [LocallyOfFiniteType Y.hom]
    [QuasiCompact Y.hom] [IsSeparated Y.hom] (Φ : Y ⟶ Y)
    [IsFinite Φ.left] [IsUniversalHomeomorphism Φ.left] :
    End.of (trace (WeilBoundedConstructible.unit ℓ Φ).compactFrobenius) =
      padicAlgClUnitEndRingHom ℓ (point Ω) (compactTrace ℓ Φ) := by
  rw [WeilBoundedConstructible.compactFrobenius_eq]
  exact trace_graded ℓ Ω (compactUnit ℓ Y) (compactUnitMap ℓ Φ)

end GradedTrace

end ModelCount

theorem compactModelCount : CompactModelCountStatement.{u} := by
  intro ℓ _ k _ _ _ _ _ _ X _ _ _ e he
  apply (bijective_padicAlgClUnitEndRingHom_point ℓ (AlgebraicClosure k)).injective
  rw [map_natCast, ← ModelCount.trace_compact]
  exact ModelCount.model_count ℓ e he

end Langlands.Ngo.Counting

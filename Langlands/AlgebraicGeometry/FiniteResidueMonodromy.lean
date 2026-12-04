import Langlands.AlgebraicGeometry.FiniteProEtaleUniversalCoverSections
import Langlands.AlgebraicGeometry.ProEtaleModuleCoverSections
import Langlands.AlgebraicGeometry.SpecifiedFreeLatticeTransition
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldModuleSheafComparison
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransportSection
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ResidueFieldTransport
import WeilConjectures.SixFunctors.ProEtale.ModuleObject.ContinuousMapCoefficientSections
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseMonodromyCoverLoop

/-!
# Reading étale monodromy from finite-coefficient transitions

A frame over a connected universal cover gives a basis of the stalk of the
étale sheaf underlying the finite-coefficient module object. The matrix of a
loop is the transition matrix restricted along the ordered projections
`(inverse transport, identity)` to the double overlap.
-/

noncomputable section

universe u

open CategoryTheory Limits Opposite MonoidalCategory MonObj Matrix AlgebraicGeometry
open AlgebraicGeometry.Scheme AlgebraicGeometry.Scheme.FiniteEtale
open AlgebraicGeometry.ProEtale AlgebraicGeometry.ProEtale.CondensedRing PadicAlgCl
open scoped CategoryTheory.Obj

-- The module objects and pullbacks used here are those of `ProEtaleModuleCoverSections`, which
-- does not use the regular monoidal structure on abelian sheaves or the monoidal structure of
-- the internal pullback comparison.
attribute [-instance] CategoryTheory.sfbRegularAbMonoidal
attribute [-instance] AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullMonoidal
  AlgebraicGeometry.ProEtale.ModuleRingedComparison.internalPullOplax
-- The lemmas on module objects used here are stated with the smallness instance
-- `essentiallySmall_of_small_of_locallySmall` for `Profinite`.
attribute [-instance] CategoryTheory.InternalAbelianSheafModule.comparison_essentiallySmall

namespace Langlands.AlgebraicGeometry

variable (ℓ : ℕ) [Fact ℓ.Prime] (E : Type) [Field E] [Algebra E (PadicAlgCl ℓ)]

/-- Multiplication by the constant residue sections on the regular module over `W`. -/
private abbrev constResidueEnd (W : Scheme.{u}) :=
  (Mod.regularEndRingHom (R := condensedRingObj
    (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) W)).comp
    (residueFieldSectionRingHom W ℓ E)

private theorem constResidueEnd_bijective (W : Scheme.{u}) [ConnectedSpace W] :
    Function.Bijective (constResidueEnd ℓ E W) := by
  have h : Function.Bijective
      (fun c : ResidueFieldCoeff.{u} ℓ E ↦ ContinuousMap.const W c.down) := by
    let x : W := Classical.arbitrary W
    refine ⟨fun a b hab ↦ ULift.ext
      (congrArg (fun f : C(W, integersResidueField ℓ E) ↦ f x) hab), fun f ↦ ?_⟩
    refine ⟨ULift.up (f x), ContinuousMap.ext fun y ↦ ?_⟩
    have hp := (isPreconnected_univ.image f f.continuous.continuousOn).subsingleton
    exact hp ⟨x, Set.mem_univ _, rfl⟩ ⟨y, Set.mem_univ _, rfl⟩
  exact Mod.regularEndRingHom_bijective.comp
    ((continuousMapCoefficientSectionRingHom_bijective W (integersResidueField ℓ E)).comp h)

section Sections

variable {X W : Scheme.{u}} (p : W ⟶ X) [WeaklyEtale p]
  (N : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) X))

set_option maxHeartbeats 1000000 in
/-- Read a module map out of the regular module as a section of the residue sheaf. -/
def residueCoverSection :
    (Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) W) ⟶
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) p).obj N) ≃+
      ((residueFieldModuleSheaf X ℓ E).obj N).obj.obj (op (ProEt.mk p)) :=
  (moduleCoverSectionAddEquiv _ p N).trans
    (AddEquiv.ofBijective
      (((residueFieldModuleSheafCompForgetIso (ℓ := ℓ) (E := E) X).app N).inv.hom.app
        (op (ProEt.mk p))).hom
      (ConcreteCategory.bijective_of_isIso _))

set_option maxHeartbeats 1000000 in
private lemma residueCoverSection_apply
    (v : Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) W) ⟶
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) p).obj N) :
    residueCoverSection ℓ E p N v =
      (((residueFieldModuleSheafCompForgetIso (ℓ := ℓ) (E := E) X).app N).inv.hom.app
        (op (ProEt.mk p))) (moduleCoverSection _ p N v) :=
  rfl

set_option maxHeartbeats 1000000 in
private lemma sheafCompose_map_smulEnd_apply (c : ResidueFieldCoeff.{u} ℓ E)
    (y : ((residueFieldModuleSheaf X ℓ E).obj N).obj.obj (op (ProEt.mk p))) :
    ((sheafCompose (ProEt.topology X) (forget₂ (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E))
      Ab.{u + 1})).map (((residueFieldModuleSheaf X ℓ E).obj N).smulEnd c)).hom.app
        (op (ProEt.mk p)) y = c • y :=
  rfl

set_option maxHeartbeats 2000000 in
/-- `moduleCoverSection_regularEnd` for the constant residue sections, for any ring structure on
the residue field that is equal to the commutative-ring form used by the comparison lemmas of
`ResidueFieldModuleSheafComparison`. Substituting the ring structure lets the kernel compare
the module objects syntactically. -/
private theorem moduleCoverSection_residueEnd_aux
    {R : Ring (integersResidueField ℓ E)} {τ : _}
    [IsCommMonObj (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ)]
    (M : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
      (condensedRingObj (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ) X))
    (s : Mod.regular (condensedRingObj
        (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ) W) ⟶
      (CondensedRing.upperStar
        (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ) p).obj M)
    (c : ResidueFieldCoeff.{u} ℓ E) (c' d')
    (hc : HEq c' (residueFieldSectionRingHom X ℓ E c))
    (hd : HEq d' (residueFieldSectionRingHom W ℓ E c))
    (hR : @CommRing.toRing _ Field.toCommRing = R) :
    moduleCoverSection _ p M ((Mod.regularEndRingHom d').asHom ≫ s) =
      ((Mod.sectionActRingHom M c').asHom.hom.app (op (ProEt.mk p)))
        (moduleCoverSection _ p M s) := by
  subst hR
  obtain rfl : τ = isTopologicalRing_residueField ℓ E := rfl
  obtain rfl := eq_of_heq hc
  obtain rfl := eq_of_heq hd
  exact moduleCoverSection_regularEnd _ p M _ _ s
    (sectionActRingHom_comp_upperStarForgetIso_inv_app p M c)

set_option maxHeartbeats 2000000 in
/-- Multiplication by a constant section gives multiplication by the same
scalar in the ordinary sheaf of residue modules. -/
theorem residueCoverSection_smul
    (v : Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) W) ⟶
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) p).obj N)
    (c : ResidueFieldCoeff.{u} ℓ E) :
    residueCoverSection ℓ E p N ((constResidueEnd ℓ E W c).asHom ≫ v) =
      c • residueCoverSection ℓ E p N v := by
  have h := moduleCoverSection_residueEnd_aux ℓ E p N v c (residueFieldSectionRingHom X ℓ E c)
    (residueFieldSectionRingHom W ℓ E c) HEq.rfl HEq.rfl rfl
  have he := ConcreteCategory.congr_hom
    (congrArg (fun f ↦ f.hom.app (op (ProEt.mk p)))
      (sectionActRingHom_comp_residueFieldModuleSheafCompForgetIso_inv_app X N c))
    (moduleCoverSection _ p N v)
  refine (residueCoverSection_apply ℓ E p N _).trans ?_
  refine (congrArg (ConcreteCategory.hom
    (((residueFieldModuleSheafCompForgetIso (ℓ := ℓ) (E := E) X).app N).inv.hom.app
      (op (ProEt.mk p)))) h).trans ?_
  refine he.trans ?_
  refine (sheafCompose_map_smulEnd_apply ℓ E p N c _).trans ?_
  exact congrArg (c • ·) (residueCoverSection_apply ℓ E p N v).symm

set_option maxHeartbeats 1300000 in
/-- The residue section of the pulled map out of the regular module is the
restriction of the original residue section along the corresponding
endomorphism of the object `p` of the pro-étale site. -/
theorem residueCoverSection_restrict (a : W ⟶ W) (ha : a ≫ p = p)
    (v : Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) W) ⟶
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) p).obj N) :
    ((residueFieldModuleSheaf X ℓ E).obj N).obj.map (coverEndomorphism p a ha).op
        (residueCoverSection ℓ E p N v) =
      residueCoverSection ℓ E p N (upperStarSectionMap _ a ha N v) := by
  have h := ConcreteCategory.congr_hom
    (((residueFieldModuleSheafCompForgetIso (ℓ := ℓ) (E := E) X).app N).inv.hom.naturality
      (coverEndomorphism p a ha).op) (moduleCoverSection _ p N v)
  refine h.symm.trans ?_
  exact congrArg (ConcreteCategory.hom
    (((residueFieldModuleSheafCompForgetIso (ℓ := ℓ) (E := E) X).app N).inv.hom.app
      (op (ProEt.mk p)))) (moduleCoverSection_restrict _ p a ha N v)

private lemma coverEndomorphism_id :
    coverEndomorphism p (𝟙 W) (Category.id_comp p) = 𝟙 (ProEt.mk p) :=
  MorphismProperty.Over.Hom.ext rfl

attribute [local instance] Abelian.hasFiniteBiproducts

variable {n : ℕ}
  (b : Mod.finiteFree (condensedRingObj (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) W) n ≅
    (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) p).obj N)

/-- The inclusion of the `i`-th summand of the finite free module. -/
private abbrev iota (V : Scheme.{u}) (i : Fin n) :
    Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) V) ⟶
      Mod.finiteFree (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) V) n :=
  biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
    (integersResidueField ℓ E)) V)) i

/-- The projection to the `i`-th summand of the finite free module. -/
private abbrev proj (V : Scheme.{u}) (i : Fin n) :
    Mod.finiteFree (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) V) n ⟶
      Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) V) :=
  biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
    (integersResidueField ℓ E)) V)) i

set_option maxHeartbeats 1000000 in
/-- The map out of the regular module with coordinates `x` in the frame `b`. -/
private def frameSection (x : Fin n → ResidueFieldCoeff.{u} ℓ E) :
    Mod.regular (condensedRingObj (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) W) ⟶
      (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
        (integersResidueField ℓ E)) p).obj N :=
  ∑ i, (constResidueEnd ℓ E W (x i)).asHom ≫ iota ℓ E W i ≫ b.hom

omit [WeaklyEtale p] in
set_option maxHeartbeats 1000000 in
private lemma frameSection_proj (x : Fin n → ResidueFieldCoeff.{u} ℓ E) (i : Fin n) :
    frameSection ℓ E p N b x ≫ b.inv ≫ proj ℓ E W i = (constResidueEnd ℓ E W (x i)).asHom := by
  classical
  simp only [frameSection, Preadditive.sum_comp, Category.assoc, Iso.hom_inv_id_assoc,
    iota, proj, biproduct.ι_π]
  rw [Finset.sum_eq_single i]
  · simp
  · intro j _ hj
    simp [hj]
  · simp

omit [WeaklyEtale p] in
set_option maxHeartbeats 1000000 in
private theorem frameSection_bijective [ConnectedSpace W] :
    Function.Bijective (frameSection ℓ E p N b) := by
  have h := constResidueEnd_bijective ℓ E W
  refine ⟨fun x y hxy ↦ funext fun i ↦ h.1 (End.ext ?_), fun v ↦ ?_⟩
  · rw [← frameSection_proj ℓ E p N b x i, ← frameSection_proj ℓ E p N b y i, hxy]
  · choose x hx using fun i ↦ h.2 (End.of (v ≫ b.inv ≫ proj ℓ E W i))
    refine ⟨x, ?_⟩
    rw [← cancel_mono b.inv]
    apply biproduct.hom_ext
    intro i
    rw [Category.assoc, frameSection_proj]
    exact congrArg End.asHom (hx i)

set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 1300000 in
/-- Over a connected cover, a free frame gives linear coordinates on the
sections of the residue sheaf. -/
def residueCoverCoordinates [ConnectedSpace W] :
    (Fin n → ResidueFieldCoeff.{u} ℓ E) ≃ₗ[ResidueFieldCoeff.{u} ℓ E]
      ((residueFieldModuleSheaf X ℓ E).obj N).obj.obj (op (ProEt.mk p)) := by
  let v (i : Fin n) := residueCoverSection ℓ E p N (iota ℓ E W i ≫ b.hom)
  let L : (Fin n → ResidueFieldCoeff.{u} ℓ E) →ₗ[ResidueFieldCoeff.{u} ℓ E]
      ((residueFieldModuleSheaf X ℓ E).obj N).obj.obj (op (ProEt.mk p)) :=
    { toFun := fun x ↦ ∑ i, x i • v i
      map_add' := fun x y ↦ by simp only [Pi.add_apply, add_smul, Finset.sum_add_distrib]
      map_smul' := fun c x ↦ by
        simp only [Pi.smul_apply, smul_eq_mul, mul_smul, Finset.smul_sum, RingHom.id_apply] }
  have h : (L : (Fin n → ResidueFieldCoeff.{u} ℓ E) → _) =
      residueCoverSection ℓ E p N ∘ frameSection ℓ E p N b := by
    funext x
    change ∑ i, x i • v i = residueCoverSection ℓ E p N (frameSection ℓ E p N b x)
    refine (Finset.sum_congr rfl fun i _ ↦
      (residueCoverSection_smul ℓ E p N (iota ℓ E W i ≫ b.hom) (x i)).symm).trans ?_
    exact (map_sum (residueCoverSection ℓ E p N) _ Finset.univ).symm
  exact LinearEquiv.ofBijective L (by
    rw [h]
    exact (residueCoverSection ℓ E p N).bijective.comp (frameSection_bijective ℓ E p N b))

set_option maxHeartbeats 1000000 in
lemma residueCoverCoordinates_single [ConnectedSpace W] (i : Fin n) :
    residueCoverCoordinates ℓ E p N b (Pi.single i 1) =
      residueCoverSection ℓ E p N (iota ℓ E W i ≫ b.hom) := by
  classical
  change (∑ j, (Pi.single i 1 : Fin n → ResidueFieldCoeff.{u} ℓ E) j •
    residueCoverSection ℓ E p N (iota ℓ E W j ≫ b.hom)) = _
  rw [Finset.sum_eq_single i]
  · rw [Pi.single_eq_same, one_smul]
  · intro j _ hj
    rw [Pi.single_eq_of_ne hj, zero_smul]
  · intro hi
    exact absurd (Finset.mem_univ i) hi

end Sections

section Transitions

/-! The frames pulled back along morphisms of covers, for an arbitrary commutative condensed
coefficient ring `Λ`. The pulled back frames are written out as composites in the statements
rather than introduced as definitions: the body of a definition contains auxiliary proofs of
instances, and comparing it with the same composite elaborated in a statement makes the kernel
unfold the pullback functors. -/

variable (Λ : Sheaf (coherentTopology Profinite.{u}) Ab.{u + 1}) [MonObj Λ] [IsCommMonObj Λ]
  {X W : Scheme.{u}} (p : W ⟶ X)
  {N : Mod (Sheaf (ProEt.topology X) Ab.{u + 1}) (condensedRingObj Λ X)} {n : ℕ}
  (b : Mod.finiteFree (condensedRingObj Λ W) n ≅ (CondensedRing.upperStar Λ p).obj N)

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma upperStarObjRegularIso_inv_eq {V : Scheme.{u}} (a : V ⟶ W) :
    (upperStarObjRegularIso Λ a).inv =
      (Functor.Monoidal.εIso (CondensedRing.upperStar Λ a)).hom := by
  apply (cancel_mono (upperStarObjRegularIso Λ a).hom).1
  rw [Iso.inv_hom_id, upperStarObjRegularIso_hom_eq, Iso.hom_inv_id]

private lemma upperStarSectionMap_eq {V : Scheme.{u}} (a : V ⟶ W) {q : V ⟶ X} (h : a ≫ p = q)
    (w : 𝟙ₘ ⟶ (CondensedRing.upperStar Λ p).obj N) :
    upperStarSectionMap Λ a h N w =
      (Functor.Monoidal.εIso (CondensedRing.upperStar Λ a)).hom ≫
        (CondensedRing.upperStar Λ a).map w ≫ (CondensedRing.upperStarComp Λ a p).inv.app N ≫
          eqToHom (congrArg (fun s ↦ (CondensedRing.upperStar Λ s).obj N) h) :=
  rfl

private lemma upperStarFiniteFreeIso_eq {V : Scheme.{u}} (a : V ⟶ W) :
    upperStarFiniteFreeIso Λ a n =
      Mod.finiteFreeIsoMap (CondensedRing.upperStar Λ a) (upperStarObjRegularIso Λ a) n :=
  rfl

/-- The frame `b` pulled back along a factorization `a ≫ p = q`, on the `i`-th summand, is the
pullback of the `i`-th frame section. -/
private lemma iota_frameAt {V : Scheme.{u}} (a : V ⟶ W) (q : V ⟶ X) (h : a ≫ p = q)
    (i : Fin n) :
    biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) i ≫
        (upperStarFiniteFreeIso Λ a n).inv ≫ (CondensedRing.upperStar Λ a).map b.hom ≫
          (CondensedRing.upperStarComp Λ a p).inv.app N ≫
            (CondensedRing.upperStarCongr Λ h).hom.app N =
      upperStarSectionMap Λ a h N
        (biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ W)) i ≫ b.hom) := by
  rw [upperStarSectionMap_eq, upperStarFiniteFreeIso_eq, Mod.ι_comp_finiteFreeIsoMap_inv_assoc,
    upperStarObjRegularIso_inv_eq, upperStarCongr_hom_app_eq_eqToHom, Functor.map_comp,
    Category.assoc]

private lemma finiteFreeTransitionOnOverlap_eq :
    finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b =
      (upperStarFiniteFreeIso Λ (pullback.fst p p) n).inv ≫
        (finiteFreeTransition (IsPullback.of_hasPullback p p) b b).hom ≫
          (upperStarFiniteFreeIso Λ (pullback.snd p p) n).hom :=
  rfl

/-- The frame pulled back along an endomorphism `a` of the cover over `X` is the change of frame
along the graph `(a, 𝟙)`, followed by the frame pulled back along the identity. -/
private lemma frameAt_eq_frameOnGraph (a : W ⟶ W) (h : a ≫ p = p) :
    (upperStarFiniteFreeIso Λ a n).inv ≫ (CondensedRing.upperStar Λ a).map b.hom ≫
        (CondensedRing.upperStarComp Λ a p).inv.app N ≫
          (CondensedRing.upperStarCongr Λ h).hom.app N =
      ((upperStarFiniteFreeIso Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)) n).inv ≫
        (CondensedRing.upperStar Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))).map
            (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) ≫
        (upperStarFiniteFreeIso Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)) n).hom) ≫
      (upperStarFiniteFreeIso Λ (𝟙 W) n).inv ≫ (CondensedRing.upperStar Λ (𝟙 W)).map b.hom ≫
        (CondensedRing.upperStarComp Λ (𝟙 W) p).inv.app N ≫
          (CondensedRing.upperStarCongr Λ (Category.id_comp p)).hom.app N := by
  have h₁ : pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm) ≫ pullback.fst p p = a :=
    pullback.lift_fst _ _ _
  have h₂ : pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm) ≫ pullback.snd p p =
      𝟙 W :=
    pullback.lift_snd _ _ _
  have hh : (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm) ≫ pullback.fst p p) ≫ p =
      (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm) ≫ pullback.snd p p) ≫ p := by
    rw [h₁, h₂, h, Category.id_comp]
  have ht := frameTransition_comp Λ b b
    (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)) (pullback.fst p p)
    (pullback.snd p p) (IsPullback.of_hasPullback p p).flip.toCommSq.w.symm hh
  rw [frameTransition_congr Λ b b h₁ h₂ hh (h.trans (Category.id_comp p).symm)] at ht
  rw [finiteFreeTransitionOnOverlap_eq, finiteFreeTransition_hom_eq Λ b b
    (IsPullback.of_hasPullback p p)]
  simp only [Iso.inv_hom_id_assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id]
  rw [reassoc_of% ht.symm]
  simp only [Iso.hom_inv_id_assoc, ← Functor.map_comp_assoc, Iso.inv_hom_id,
    CategoryTheory.Functor.map_id, Category.id_comp, Iso.hom_inv_id_app_assoc]
  rw [upperStarCongr_hom_app_trans' _ _ _ h]

omit [IsCommMonObj Λ] in
/-- A composite out of the `i`-th summand through a morphism `φ` of free module objects is the
combination of the composites out of the summands with the entries of `φ`. -/
private lemma ι_comp_comp_eq_sum {V : Scheme.{u}} {m : ℕ}
    (φ : Mod.finiteFree (condensedRingObj Λ V) m ⟶ Mod.finiteFree (condensedRingObj Λ V) n)
    {Y : Mod (Sheaf (ProEt.topology V) Ab.{u + 1}) (condensedRingObj Λ V)}
    (F : Mod.finiteFree (condensedRingObj Λ V) n ⟶ Y) (i : Fin m) :
    biproduct.ι (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ V)) i ≫ φ ≫ F =
      ∑ j, (Mod.finFreeEntry φ j i).asHom ≫
        biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) j ≫ F := by
  calc _ = biproduct.ι (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ V)) i ≫ φ ≫
        (∑ j, biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) j ≫
          biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) j) ≫ F := by
        rw [biproduct.total, Category.id_comp]
    _ = ∑ j, (biproduct.ι (fun _ : Fin m ↦ Mod.regular (condensedRingObj Λ V)) i ≫ φ ≫
          biproduct.π (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) j) ≫
        biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ V)) j ≫ F := by
        simp only [Preadditive.sum_comp, Preadditive.comp_sum, Category.assoc]
    _ = _ := rfl

/-- The entries of the change of frame along the graph are the restrictions of the entries of the
overlap transition along the graph. -/
private lemma finFreeEntry_frameOnGraph (a : W ⟶ W) (h : a ≫ p = p) (i j : Fin n) :
    Mod.finFreeEntry ((upperStarFiniteFreeIso Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)) n).inv ≫
        (CondensedRing.upperStar Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))).map
            (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) ≫
        (upperStarFiniteFreeIso Λ
          (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)) n).hom) j i =
      restrictEnd Λ (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))
        (Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)
          j i) :=
  congrFun (congrFun (finFreeMatrix_upperStar Λ
    (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))
    (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)) j) i

/-- The pullback of the `i`-th frame section along an endomorphism `a` of the cover over `X` is
the combination of the frame sections, pulled back along the identity, whose coefficients are the
entries of the overlap transition restricted along the graph `(a, 𝟙)`. -/
theorem upperStarSectionMap_frame (a : W ⟶ W) (h : a ≫ p = p) (i : Fin n) :
    upperStarSectionMap Λ a h N
        (biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ W)) i ≫ b.hom) =
      ∑ j, (restrictEnd Λ (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))
          (Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)
            j i)).asHom ≫
        upperStarSectionMap Λ (𝟙 W) (Category.id_comp p) N
          (biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj Λ W)) j ≫ b.hom) := by
  rw [← iota_frameAt Λ p b a p h i, frameAt_eq_frameOnGraph Λ p b a h, ι_comp_comp_eq_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [finFreeEntry_frameOnGraph Λ p b a h i j, iota_frameAt Λ p b (𝟙 W) p (Category.id_comp p) j]

end Transitions

section ResidueEntries

variable {X W : Scheme.{u}} (p : W ⟶ X)
  {N : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) X)}
  {n : ℕ}
  (b : Mod.finiteFree (condensedRingObj (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) W) n ≅
    (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) p).obj N)

attribute [local instance] Abelian.hasFiniteBiproducts

set_option maxHeartbeats 2000000 in
/-- Multiplication by the section of the constant function `c` is multiplication by the constant
residue section `c`. -/
private lemma regularEnd_const_eq (V : Scheme.{u}) (c : ResidueFieldCoeff.{u} ℓ E) :
    Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom V (integersResidueField ℓ E)
        (ContinuousMap.const V c.down)) =
      constResidueEnd ℓ E V c := by
  have hk : ContinuousMap.const V c.down =
      algebraMap (integersResidueField ℓ E) C(V, integersResidueField ℓ E)
        (ULift.ringEquiv c) :=
    ContinuousMap.ext fun x ↦ by
      rw [ContinuousMap.const_apply, _root_.algebraMap_apply, smul_eq_mul, _root_.mul_one]
      rfl
  rw [hk, RingHom.comp_apply, residueFieldSectionRingHom_apply]

set_option maxHeartbeats 2000000 in
/-- The restriction of multiplication by the section of a continuous function `f` is
multiplication by the section of the composite, for any ring structure on the residue field that
is equal to the commutative-ring form used by
`Γ_map_condensedPullbackHom_continuousMapCoefficientSectionRingHom`. Substituting the ring
structure lets the kernel compare the coefficient ring objects syntactically. -/
private theorem restrictEnd_regularEnd_aux {V V' : Scheme.{u}} (g : V' ⟶ V)
    {R : Ring (integersResidueField ℓ E)} {τ : _}
    [IsCommMonObj (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ)]
    (f : C(V, integersResidueField ℓ E))
    (x : End (Mod.regular (condensedRingObj
      (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ) V)))
    (y : End (Mod.regular (condensedRingObj
      (@Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E) _ R τ) V')))
    (hx : HEq x (Mod.regularEndRingHom
      (continuousMapCoefficientSectionRingHom V (integersResidueField ℓ E) f)))
    (hy : HEq y (Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom V'
      (integersResidueField ℓ E) (f.comp g.base.hom))))
    (hR : @CommRing.toRing _ Field.toCommRing = R) :
    restrictEnd _ g x = y := by
  subst hR
  obtain rfl : τ = PadicAlgCl.isTopologicalRing_integersResidueField ℓ E := rfl
  obtain rfl := eq_of_heq hx
  obtain rfl := eq_of_heq hy
  rw [restrictEnd_regularEndRingHom,
    Γ_map_condensedPullbackHom_continuousMapCoefficientSectionRingHom]

set_option maxHeartbeats 2000000 in
/-- An entry of the overlap transition that is the section of a continuous function `s`, restricted
along the graph `(a, 𝟙)` on which `s` is constant with value `c`, is the section of the constant
function `c`. -/
private lemma restrictEnd_graph_entry_const (a : W ⟶ W) (h : a ≫ p = p) (i j : Fin n)
    (s : C((pullback p p : Scheme.{u}), integersResidueField ℓ E))
    (c : ResidueFieldCoeff.{u} ℓ E)
    (hs : Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) j i =
      Mod.regularEndRingHom
        (continuousMapCoefficientSectionRingHom _ (integersResidueField ℓ E) s))
    (hc : ∀ x : W,
      s ((pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)).base x) = c.down) :
    restrictEnd _ (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))
        (Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)
          j i) =
      Mod.regularEndRingHom (continuousMapCoefficientSectionRingHom W (integersResidueField ℓ E)
        (ContinuousMap.const W c.down)) := by
  have hk : s.comp (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)).base.hom =
      ContinuousMap.const W c.down := ContinuousMap.ext hc
  -- The ring structure is given explicitly so that the conclusion is syntactically the goal.
  refine restrictEnd_regularEnd_aux ℓ E (R := DivisionRing.toRing) _ s _ _ ?_ ?_ ?_
  · exact heq_of_eq hs
  · exact hk ▸ HEq.rfl
  · rfl

set_option maxHeartbeats 2000000 in
/-- An entry of the overlap transition that is the section of a continuous function `s`, restricted
along the graph `(a, 𝟙)` on which `s` is constant with value `c`, is the constant section `c`. -/
private lemma restrictEnd_graph_entry (a : W ⟶ W) (h : a ≫ p = p) (i j : Fin n)
    (s : C((pullback p p : Scheme.{u}), integersResidueField ℓ E))
    (c : ResidueFieldCoeff.{u} ℓ E)
    (hs : Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b) j i =
      Mod.regularEndRingHom
        (continuousMapCoefficientSectionRingHom _ (integersResidueField ℓ E) s))
    (hc : ∀ x : W,
      s ((pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm)).base x) = c.down) :
    restrictEnd _ (pullback.lift a (𝟙 W) (h.trans (Category.id_comp p).symm))
        (Mod.finFreeEntry (finiteFreeTransitionOnOverlap (IsPullback.of_hasPullback p p) b b)
          j i) =
      constResidueEnd ℓ E W c :=
  (restrictEnd_graph_entry_const ℓ E p b a h i j s c hs hc).trans (regularEnd_const_eq ℓ E W c)

end ResidueEntries

section Monodromy

variable [Algebra ℚ_[ℓ] E] [IsScalarTower ℚ_[ℓ] E (PadicAlgCl ℓ)] [FiniteDimensional ℚ_[ℓ] E]

local instance : Finite (ResidueFieldCoeff.{u} ℓ E) :=
  inferInstanceAs (Finite (ULift.{u + 1} (integersResidueField ℓ E)))

variable {X : Scheme.{u}} {Ω : Type u} [Field Ω] (U : UniversalCovers X Ω)
  (t : Spec (.of (AlgebraicClosure Ω)) ⟶ X)
  (π : Type u) [Group π] [∀ Q, MulAction π ((fiber t).obj Q)]
  [PreGaloisCategory.IsNaturalSMul (fiber t) π]
  {B : Sheaf X.smallEtaleTopology (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E))}
  (hB : IsFiniteLocallyConstantSheaf B)
  {N : Mod (Sheaf (ProEt.topology X) Ab.{u + 1})
    (condensedRingObj (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) X)}
  (e : (comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) X).obj B ≅
    (residueFieldModuleSheaf X ℓ E).obj N)
  {n : ℕ}
  (b : Mod.finiteFree (condensedRingObj (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) (U.cover t)) n ≅
    (CondensedRing.upperStar (Profinite.continuousMapRingObj.{u}
      (integersResidueField ℓ E)) (U.proj t)).obj N)

local instance : WeaklyEtale (U.proj t) := U.weaklyEtale_proj t

attribute [local instance] Abelian.hasFiniteBiproducts

private lemma loop_inverseTransport_id (σ : Aut (fiber t)) (x : U.cover t) :
    U.loop t ((pullback.lift (U.transport σ.asIso).inv (𝟙 (U.cover t))
      ((U.transport_inv_proj σ.asIso).trans (Category.id_comp (U.proj t)).symm)).base x) = σ := by
  let a := (U.transport σ.asIso).inv
  let z := pullback.lift a (𝟙 (U.cover t))
    ((U.transport_inv_proj σ.asIso).trans (Category.id_comp (U.proj t)).symm)
  have hz : z = a ≫ UniversalCovers.graph (U := U) t σ := by
    apply pullback.hom_ext
    · rw [pullback.lift_fst, Category.assoc, UniversalCovers.graph_fst, Category.comp_id]
    · rw [pullback.lift_snd, Category.assoc, UniversalCovers.graph_snd]
      exact (Iso.inv_hom_id _).symm
  exact UniversalCovers.loop_apply_of_eq_comp t z a σ hz x

include e in
set_option synthInstance.maxHeartbeats 1000000 in
set_option maxHeartbeats 2600000 in
/-- The entries of the monodromy matrix are obtained by restricting the residue
transition to the two projections `(inverse transport, identity)` on the cover. -/
theorem exists_basis_galoisRep_of_residueTransitions
    (A : Aut (fiber t) → Matrix (Fin n) (Fin n) (ResidueFieldCoeff.{u} ℓ E))
    (s : Fin n → Fin n →
      C((pullback (U.proj t) (U.proj t) : Scheme.{u}), integersResidueField ℓ E))
    (hs : ∀ i j, Mod.finFreeEntry (finiteFreeTransitionOnOverlap
        (IsPullback.of_hasPullback (U.proj t) (U.proj t)) b b) j i =
      Mod.regularEndRingHom
        (continuousMapCoefficientSectionRingHom _ (integersResidueField ℓ E) (s i j)))
    (hA : ∀ i j x, s i j x = (A (U.loop t x) j i).down) :
    ∃ c : Module.Basis (Fin n) (ResidueFieldCoeff.{u} ℓ E)
        (ToType (((pointSmallEtale t).sheafFiber
          (A := ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E))).obj B)),
      ∀ g, LinearMap.toMatrix c c (hB.galoisRep t π g) =
        A (PreGaloisCategory.toAut (fiber t) π g) := by
  let _ : ConnectedSpace (U.cover t) := U.connectedSpace t
  let ev := proEtaleCoverStalkEval t B (P := ProEt.mk (U.proj t)) (U.pt t) (U.pt_proj t)
  let v : ((residueFieldModuleSheaf X ℓ E).obj N).obj.obj (op (ProEt.mk (U.proj t))) ≅
      ((comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) X).obj B).obj.obj
        (op (ProEt.mk (U.proj t))) :=
    ((sheafToPresheaf _ _).mapIso e.symm).app (op (ProEt.mk (U.proj t)))
  let evIso := LinearEquiv.ofBijective ev.hom (bijective_proEtaleCoverStalkEval U t hB)
  let coord := (residueCoverCoordinates ℓ E (U.proj t) N b).trans
    (v.toLinearEquiv.trans evIso)
  let c := (Pi.basisFun (ResidueFieldCoeff.{u} ℓ E) (Fin n)).map coord
  -- The frame sections `w j` and their images in the étale stalk.
  let w (j : Fin n) := residueCoverSection ℓ E (U.proj t) N (iota ℓ E (U.cover t) j ≫ b.hom)
  have hc (j : Fin n) : c j = ev (v.hom (w j)) := by
    change coord ((Pi.basisFun (ResidueFieldCoeff.{u} ℓ E) (Fin n)) j) = _
    rw [Pi.basisFun_apply]
    change ev (v.hom (residueCoverCoordinates ℓ E (U.proj t) N b (Pi.single j 1))) = _
    rw [residueCoverCoordinates_single]
  have hid (j : Fin n) : residueCoverSection ℓ E (U.proj t) N
      (upperStarSectionMap _ (𝟙 (U.cover t)) (Category.id_comp (U.proj t)) N
        (biproduct.ι (fun _ : Fin n ↦ Mod.regular (condensedRingObj
          (Profinite.continuousMapRingObj.{u} (integersResidueField ℓ E)) (U.cover t))) j ≫
          b.hom)) = w j := by
    have h := residueCoverSection_restrict ℓ E (U.proj t) N (𝟙 (U.cover t))
      (Category.id_comp (U.proj t)) (iota ℓ E (U.cover t) j ≫ b.hom)
    rw [coverEndomorphism_id, op_id, CategoryTheory.Functor.map_id,
      ConcreteCategory.id_apply] at h
    exact h.symm
  let D (g : π) := A (PreGaloisCategory.toAut (fiber t) π g)
  have hact (g : π) (i : Fin n) : hB.galoisRep t π g (c i) = ∑ j, D g j i • c j := by
    let a := (U.transport (PreGaloisCategory.toAut (fiber t) π g).asIso).inv
    have ha : a ≫ U.proj t = U.proj t :=
      U.transport_inv_proj (PreGaloisCategory.toAut (fiber t) π g).asIso
    have he : proEtaleCoverStalkEval t B (P := ProEt.mk (U.proj t)) (U.pt t ≫ a)
        ((Category.assoc _ _ _).trans ((congrArg (U.pt t ≫ ·) ha).trans (U.pt_proj t)))
        (v.hom (w i)) = hB.galoisRep t π g (ev (v.hom (w i))) :=
      proEtaleUniversalCover_eval_inverseTransport U t hB π g (v.hom (w i))
    have hr := ConcreteCategory.congr_hom (proEtaleCoverStalkEval_restrict t B
      (coverEndomorphism (U.proj t) a ha) (U.pt t) (U.pt_proj t)) (v.hom (w i))
    rw [ConcreteCategory.comp_apply] at hr
    have hn : ((comparisonUpperStar (ModuleCat.{u + 1} (ResidueFieldCoeff.{u} ℓ E)) X).obj
          B).obj.map (coverEndomorphism (U.proj t) a ha).op (v.hom (w i)) =
        v.hom (((residueFieldModuleSheaf X ℓ E).obj N).obj.map
          (coverEndomorphism (U.proj t) a ha).op (w i)) :=
      (ConcreteCategory.congr_hom (e.inv.hom.naturality (coverEndomorphism (U.proj t) a ha).op)
        (w i)).symm
    have hentry (j : Fin n) := restrictEnd_graph_entry ℓ E (U.proj t) b a ha i j (s i j)
      (D g j i) (hs i j) (fun x ↦ (hA i j _).trans (congrArg (fun σ ↦ (A σ j i).down)
        (loop_inverseTransport_id U t (PreGaloisCategory.toAut (fiber t) π g) x)))
    have hsec : residueCoverSection ℓ E (U.proj t) N
        (upperStarSectionMap _ a ha N (iota ℓ E (U.cover t) i ≫ b.hom)) =
          ∑ j, D g j i • w j := by
      rw [upperStarSectionMap_frame _ (U.proj t) b a ha i, map_sum]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [hentry j, residueCoverSection_smul, hid j]
    have hres := residueCoverSection_restrict ℓ E (U.proj t) N a ha
      (iota ℓ E (U.cover t) i ≫ b.hom)
    rw [hc i, ← he]
    refine hr.symm.trans ((congrArg (ConcreteCategory.hom ev) hn).trans ?_)
    refine (congrArg (fun y ↦ ConcreteCategory.hom ev (ConcreteCategory.hom v.hom y))
      (hres.trans hsec)).trans ?_
    rw [map_sum, map_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [map_smul, map_smul, hc j]
  refine ⟨c, fun g ↦ Matrix.ext fun j i ↦ ?_⟩
  rw [LinearMap.toMatrix_apply, hact]
  exact congrFun (c.repr_sum_self (D g · i)) j

end Monodromy

end Langlands.AlgebraicGeometry

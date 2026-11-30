import Langlands.Correspondence.Laumon.BoundaryInertiaField
import Langlands.Correspondence.Laumon.BoundarySpecialization
import WeilConjectures.SixFunctors.ProEtale.Adic.LisseStrictlyHenselian

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry Opposite

namespace Langlands.Henniart.Laumon

open Scheme ProEtale

set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 400000
set_option backward.isDefEq.respectTransparency.types false

section FieldTower

variable {K L Ω : Type u} [Field K] [Field L] [Field Ω]
  [Algebra K L] [Algebra L Ω] [Algebra K Ω] [IsScalarTower K L Ω]
  [Algebra.IsSeparable K L] [Algebra.IsSeparable L Ω] [Algebra.IsSeparable K Ω]
  {Y : Scheme.{u}} (g : Spec (.of K) ⟶ Y) [WeaklyEtale g]

/-- Viewing `Spec Ω` over the base through either field of a tower gives the same site
object up to the identity on the underlying scheme. -/
def fieldExtObjTowerIso :
    fieldExtObj Ω g ≅ fieldExtObj Ω (specFieldMap K L ≫ g) :=
  MorphismProperty.Over.isoMk (Iso.refl _) (by
    have h : specFieldMap L Ω ≫ specFieldMap K L = specFieldMap K Ω := by
      rw [← Spec.map_comp]
      exact congrArg Spec.map (CommRingCat.hom_ext
        (RingHom.ext fun r ↦ (IsScalarTower.algebraMap_apply K L Ω r).symm))
    change 𝟙 _ ≫ (specFieldMap L Ω ≫ specFieldMap K L ≫ g) = specFieldMap K Ω ≫ g
    rw [Category.id_comp, ← Category.assoc, h])

/-- Restricting scalars on a field automorphism preserves its induced site map. -/
theorem fieldExtObjTowerIso_hom_naturality (σ : Gal(Ω/L)) :
    fieldExtAut g (σ.restrictScalars K) ≫ (fieldExtObjTowerIso g).hom =
      (fieldExtObjTowerIso g).hom ≫ fieldExtAut (specFieldMap K L ≫ g) σ := by
  apply MorphismProperty.Over.Hom.ext
  change Spec.map (CommRingCat.ofHom σ.toRingHom) ≫ 𝟙 _ =
    𝟙 _ ≫ Spec.map (CommRingCat.ofHom σ.toRingHom)
  rw [Category.comp_id, Category.id_comp]

end FieldTower

section Site

variable {X Y : Scheme.{u}} (j : X ⟶ Y)

private theorem comp_homToPullback_eq {T T' : X.ProEt} {V : Y.ProEt} (e : T' ⟶ T)
    (a : T.left ⟶ V.left) (a' : T'.left ⟶ V.left)
    (ha : a ≫ V.hom = T.hom ≫ j) (ha' : a' ≫ V.hom = T'.hom ≫ j)
    (he : e.left ≫ a = a') :
    e ≫ homToPullback j a ha = homToPullback j a' ha' := by
  apply MorphismProperty.Over.Hom.ext
  apply pullback.hom_ext
  · change (e.left ≫ (homToPullback j a ha).left) ≫ pullback.fst V.hom j =
      (homToPullback j a' ha').left ≫ pullback.fst V.hom j
    rw [Category.assoc, homToPullback_left_fst, homToPullback_left_fst, he]
  · change (e.left ≫ (homToPullback j a ha).left) ≫ pullback.snd V.hom j =
      (homToPullback j a' ha').left ≫ pullback.snd V.hom j
    rw [Category.assoc, homToPullback_left_snd, homToPullback_left_snd, MorphismProperty.Over.w e]

private theorem isIso_homToPullback_of_isPullback {T : X.ProEt} {V : Y.ProEt}
    (a : T.left ⟶ V.left) (h : IsPullback a T.hom V.hom j) :
    IsIso (homToPullback j a h.w) := by
  let h' := IsPullback.of_hasPullback V.hom j
  let e : T ≅ (MorphismProperty.Over.pullback @WeaklyEtale ⊤ j).obj V :=
    MorphismProperty.Over.isoMk (h.isoIsPullback _ _ h') (h.isoIsPullback_hom_snd _ _ h')
  have he : homToPullback j a h.w = e.hom := by
    apply MorphismProperty.Over.Hom.ext
    apply pullback.hom_ext
    · exact (homToPullback_left_fst j a h.w).trans (h.isoIsPullback_hom_fst _ _ h').symm
    · exact (homToPullback_left_snd j a h.w).trans (h.isoIsPullback_hom_snd _ _ h').symm
  rw [he]
  infer_instance

end Site

/-- For a lisse sheaf, restriction from a strictly henselian affine object with connected
spectrum to a field-valued object over it is an isomorphism on sections. -/
theorem isIso_sectionsMap_of_strictlyHenselian {ℓ : ℕ} [Fact ℓ.Prime] {Y : Scheme.{u}}
    {R L : Type u} [CommRing R] [IsStrictlyHenselianLocalRing R]
    [ConnectedSpace (Spec (.of R))] [Field L]
    (F : LisseSheaf ℓ Y) (r : Spec (.of R) ⟶ Y) [WeaklyEtale r]
    (s : Spec (.of L) ⟶ Y) [WeaklyEtale s] (d : ProEt.mk s ⟶ ProEt.mk r) :
    IsIso (F.obj.X.obj.map d.op) := by
  let A := WeilCoefficients.{u} ℓ
  let P := F.obj.X
  obtain ⟨n, ⟨E⟩⟩ := (F.upperStar ℓ r).property.exists_iso_biproduct_unit_of_isStrictlyHenselian
  let a : Spec (.of L) ⟶ Spec (.of R) := d.left
  have : IsIso ((globalSectionsToUpperStar A d.left).app ((F.upperStar ℓ r).obj.X)) :=
    isIso_globalSectionsToUpperStar_app_of_iso_biproduct a E
  have hres : IsIso ((resOver A d.left (MorphismProperty.Over.w d)).app P) := by
    rw [resOver_app]
    exact IsIso.comp_isIso' ‹_› (Functor.map_isIso _ (asIso
      ((upperStarFactor A (MorphismProperty.Over.w d)).inv.app P)).hom)
  let g := germ A (ProEt.mk s).hom P (diagLift (ProEt.mk s))
  have : IsIso g := isIso_germ_diagLift A P (ProEt.mk s)
  have hg : P.obj.map d.op ≫ g = germ A (ProEt.mk r).hom P (diagLift (ProEt.mk r)) ≫
      (resOver A d.left (MorphismProperty.Over.w d)).app P :=
    map_comp_germ_diagLift A P d
  have : IsIso (P.obj.map d.op ≫ g) := by
    rw [hg]
    exact IsIso.comp_isIso' (isIso_germ_diagLift A P (ProEt.mk r)) hres
  exact IsIso.of_isIso_comp_right (P.obj.map d.op) g

section Curve

variable {C : Scheme.{u}} [IsIntegral C] (U : C.Opens) [Nonempty U] {W : C.Opens} [Nonempty W]
  (hW : IsAffineOpen W) {ℓ : ℕ} [Fact ℓ.Prime] (F : LisseSheaf ℓ U)

local notation "Ω₀" => SeparableClosure C.functionField
local notation "η" => curveGenericPoint C U
set_option quotPrecheck false in
local notation "Aₛ" Q => inertiaIntegersObj (R := Γ(C, W)) (K := C.functionField) (Ω := Ω₀) Q

variable (Q : Ideal (integralClosure Γ(C, W) (SeparableClosure C.functionField))) [Q.IsMaximal]
  [WeaklyEtale (specInertiaInvariantsTo hW Q)]

/-- The lift through the inertia fixed field to the base-changed neighbourhood. -/
def boundaryInertiaHom : ProEt.mk (boundaryInertiaPoint Q U) ⟶
    (MorphismProperty.Over.pullback @WeaklyEtale ⊤ U.ι).obj (boundaryNeighbourhood hW Q) :=
  homToPullback U.ι (boundaryInertiaInclusion Q) (boundaryInertiaInclusion_comp Q U hW)

/-- The generic lift to the base-changed neighbourhood factors through the inertia field. -/
theorem boundaryGenericHom_factor :
    (fieldExtObjTowerIso (L := placeInertiaField Q) η).hom ≫
        fieldExtHom Ω₀ (boundaryInertiaPoint Q U) ≫ boundaryInertiaHom U hW Q =
      boundaryGenericHom U hW Q := by
  rw [← Category.assoc]
  apply comp_homToPullback_eq
  change (𝟙 _ ≫ specFieldMap (placeInertiaField Q) Ω₀) ≫ boundaryInertiaInclusion Q =
    boundaryGenericLift Q
  simpa only [Category.id_comp] using boundaryGenericLift_factor Q

variable [IsDedekindDomain Γ(C, W)] (z : C) (hzW : z ∈ W)
  [(hW.primeIdealOf ⟨z, hzW⟩).asIdeal.IsMaximal]
  [Q.LiesOver (hW.primeIdealOf ⟨z, hzW⟩).asIdeal]

include hzW in
/-- Sections over the inertia-invariant neighbourhood pulled back to the open curve agree
with sections over the inertia fixed field. -/
theorem isIso_boundaryInertiaSectionsMap (hp0 : (hW.primeIdealOf ⟨z, hzW⟩).asIdeal ≠ ⊥) :
    IsIso (F.obj.X.obj.map (boundaryInertiaHom U hW Q).op) := by
  by_cases hzU : z ∈ U
  · let k := boundaryInteriorLift Q U hW z hzW hzU
    have hk : k ≫ U.ι = specInertiaInvariantsTo hW Q := boundaryInteriorLift_comp Q U hW z hzW hzU
    have : WeaklyEtale (k ≫ U.ι) := hk.symm ▸ ‹_›
    have : WeaklyEtale k := WeaklyEtale.of_comp k U.ι
    have hpb : IsPullback (𝟙 (Spec (Aₛ Q))) k (specInertiaInvariantsTo hW Q) U.ι :=
      boundaryInteriorIsPullback Q U hW z hzW hzU
    let e : ProEt.mk k ⟶
        (MorphismProperty.Over.pullback @WeaklyEtale ⊤ U.ι).obj (boundaryNeighbourhood hW Q) :=
      homToPullback U.ι (V := ProEt.mk k) (U := boundaryNeighbourhood hW Q) (𝟙 _) hpb.w
    have : IsIso e :=
      isIso_homToPullback_of_isPullback U.ι (T := ProEt.mk k) (V := boundaryNeighbourhood hW Q)
        (𝟙 (Spec (Aₛ Q))) hpb
    have hd : boundaryInertiaInclusion Q ≫ k = boundaryInertiaPoint Q U := by
      apply (cancel_mono U.ι).1
      rw [Category.assoc, hk, boundaryInertiaInclusion_comp Q U hW]
    let d : ProEt.mk (boundaryInertiaPoint Q U) ⟶ ProEt.mk k :=
      MorphismProperty.Over.homMk (boundaryInertiaInclusion Q) hd
    have hde : d ≫ e = boundaryInertiaHom U hW Q :=
      comp_homToPullback_eq U.ι (V := boundaryNeighbourhood hW Q) d (𝟙 _) _
        hpb.w (boundaryInertiaInclusion_comp Q U hW) (Category.comp_id _)
    let := (Aₛ Q).commRing
    let : IsDomain (Aₛ Q) :=
      Function.Injective.isDomain (Ideal.inertiaInvariantsToField C.functionField Q)
        (Ideal.injective_inertiaInvariantsToField C.functionField Q)
    let := IsSepClosure.sep_closed C.functionField (K := Ω₀)
    have : IsStrictlyHenselianLocalRing (Aₛ Q) :=
      isStrictlyHenselianLocalRing_inertiaInvariants_of_isAffineOpen hW Q
    have : IsIso (F.obj.X.obj.map d.op) :=
      isIso_sectionsMap_of_strictlyHenselian (R := Aₛ Q) F k (boundaryInertiaPoint Q U) d
    rw [← hde, op_comp, Functor.map_comp]
    infer_instance
  · have : IsIso (boundaryInertiaHom U hW Q) :=
      isIso_homToPullback_of_isPullback U.ι (T := ProEt.mk (boundaryInertiaPoint Q U))
        (V := boundaryNeighbourhood hW Q) (boundaryInertiaInclusion Q)
        (boundaryInertiaIsPullback Q U hW z hzW hzU hp0)
    infer_instance

end Curve

end Langlands.Henniart.Laumon

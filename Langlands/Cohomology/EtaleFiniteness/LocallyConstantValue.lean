import Langlands.Cohomology.EtaleFiniteness.LocallyConstantInverseImage
import Langlands.Cohomology.EtaleFiniteness.LocallyConstantScalarCokernel
import Langlands.Geometry.EtaleScalarExtensionPullback
import Mathlib.AlgebraicGeometry.Morphisms.FlatMono
import Mathlib.AlgebraicGeometry.Sites.EtalePoint
import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure
import WeilConjectures.Mathlib.CategoryTheory.Sites.Point.ConstantSheaf

/-! # The value of a locally constant étale module sheaf -/

noncomputable section

namespace Langlands.Cohomology

open _root_.AlgebraicGeometry CategoryTheory CategoryTheory.Limits Opposite
open Langlands.Geometry Langlands.Geometry.EtaleDerivedSections
open Langlands.Geometry.EtaleInverseImage
open Langlands.Geometry.EtaleCohomologyAction

universe u

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

variable {R : Type u} [CommRing R] {X Y : Scheme.{u}}

local notation "I[" f "]" => inverseImage f R
local notation "Const[" S "]" => constantSheaf (Scheme.smallEtaleTopology S) (ModuleCat R)

/-- Every point has an étale neighbourhood on which the sheaf is constant
with the specified module as its value. -/
def IsEtaleLocallyConstantWithValue (F : ModuleSheaf X R) (M : ModuleCat.{u} R) : Prop :=
  ∀ x : X, ∃ U : X.Etale, x ∈ Set.range U.hom.base ∧
    haveI : Etale U.hom := U.prop
    Nonempty ((EtalePullback.restriction U.hom (ModuleCat.{u} R)).obj F ≅ Const[U.left].obj M)

/-- Replacing the sheaf by an isomorphic one keeps the same locally
constant value. -/
theorem IsEtaleLocallyConstantWithValue.ofIso {F F' : ModuleSheaf X R}
    {M : ModuleCat.{u} R} (h : IsEtaleLocallyConstantWithValue F M) (e : F' ≅ F) :
    IsEtaleLocallyConstantWithValue F' M := by
  intro x
  obtain ⟨U, hx, ⟨eU⟩⟩ := h x
  have : Etale U.hom := U.prop
  exact ⟨U, hx, ⟨(EtalePullback.restriction U.hom (ModuleCat.{u} R)).mapIso e ≪≫ eU⟩⟩

/-- Replacing the specified value by an isomorphic module retains a
local trivialization. -/
theorem IsEtaleLocallyConstantWithValue.ofValueIso {F : ModuleSheaf X R}
    {M N : ModuleCat.{u} R} (h : IsEtaleLocallyConstantWithValue F M) (e : M ≅ N) :
    IsEtaleLocallyConstantWithValue F N := by
  intro x
  obtain ⟨U, hx, ⟨eU⟩⟩ := h x
  exact ⟨U, hx, ⟨eU ≪≫ Const[U.left].mapIso e⟩⟩

/-- A constant value on the slice over a surjective étale object gives that
locally constant value on the base. -/
theorem isEtaleLocallyConstantWithValue_of_overPullbackIso {F : ModuleSheaf X R}
    (V : X.Etale) (hV : Function.Surjective V.hom.base) (M : ModuleCat.{u} R)
    (e : (X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).obj F ≅
      (X.smallEtaleTopology.overPullback (ModuleCat.{u} R) V).obj (Const[X].obj M)) :
    IsEtaleLocallyConstantWithValue F M := by
  intro x
  have : Etale V.hom := V.prop
  let Φ := ((EtaleSlice.siteEquivalence V).sheafCongr (X.smallEtaleTopology.over V)
    V.left.smallEtaleTopology (ModuleCat.{u} R)).functor
  exact ⟨V, hV x, ⟨(overPullbackSliceRestrictionIso V (ModuleCat.{u} R)).symm.app F ≪≫
    Φ.mapIso e ≪≫ (overPullbackSliceRestrictionIso V (ModuleCat.{u} R)).app (Const[X].obj M) ≪≫
    (EtalePullback.constantPullbackIso V.hom (ModuleCat.{u} R)).app M⟩⟩

/-- Inverse image retains the specified locally constant value. -/
theorem IsEtaleLocallyConstantWithValue.inverseImage {F : ModuleSheaf X R}
    {M : ModuleCat.{u} R} (h : IsEtaleLocallyConstantWithValue F M) (f : Y ⟶ X) :
    IsEtaleLocallyConstantWithValue (I[f].obj F) M := by
  intro y
  obtain ⟨U, ⟨u, hu⟩, ⟨e⟩⟩ := h (f.base y)
  have : Etale U.hom := U.prop
  obtain ⟨w, -, hw⟩ := Scheme.Pullback.exists_preimage_pullback u y hu
  refine ⟨Scheme.Etale.mk (pullback.snd U.hom f), ⟨w, hw⟩, ⟨?_⟩⟩
  exact (inverseImageIsoRestriction (pullback.snd U.hom f) R).symm.app _ ≪≫
    (inverseImageComp R f (pullback.snd U.hom f)).app F ≪≫
    (inverseImageCongr R (pullback.condition (f := U.hom) (g := f)).symm).app F ≪≫
    (inverseImageComp R U.hom (pullback.fst U.hom f)).symm.app F ≪≫
    I[pullback.fst U.hom f].mapIso ((inverseImageIsoRestriction U.hom R).app F ≪≫ e) ≪≫
    (inverseImageConstantIso (pullback.fst U.hom f) R).app M

private def constantValueIso {S : Scheme.{u}} (x : S) {M N : ModuleCat.{u} R}
    (e : Const[S].obj M ≅ Const[S].obj N) : M ≅ N := by
  let Ω := AlgebraicClosure (S.residueField x)
  let t : Spec (.of Ω) ⟶ S :=
    Spec.algebraMap (S.residueField x) Ω ≫ S.fromSpecResidueField x
  let pt := Scheme.pointSmallEtale t
  exact (pt.sheafFiberConstantSheafIso M).symm ≪≫ pt.sheafFiber.mapIso e ≪≫
    pt.sheafFiberConstantSheafIso N

/-- If the inverse image of a finite locally constant sheaf along a dense
map has a specified locally constant value, then the original sheaf has
that value. Each étale trivialization meets the dense image, and there
the two constant modules are compared on a geometric fibre. -/
theorem IsFiniteLocallyConstantEtaleSheaf.withValue_of_dense {F : ModuleSheaf X R}
    (hF : IsFiniteLocallyConstantEtaleSheaf F) (j : Y ⟶ X) (hj : Dense (Set.range j.base))
    {M : ModuleCat.{u} R} (hM : IsEtaleLocallyConstantWithValue (I[j].obj F) M) :
    IsEtaleLocallyConstantWithValue F M := by
  intro x
  obtain ⟨U, N, hx, _, ⟨eU⟩⟩ := hF x
  have : Etale U.hom := U.prop
  obtain ⟨_, ⟨y, rfl⟩, ⟨u, hu⟩⟩ :=
    hj.exists_mem_open U.hom.isOpenMap.isOpen_range ⟨x, hx⟩
  obtain ⟨V, ⟨v, hv⟩, ⟨eV⟩⟩ := hM y
  have : Etale V.hom := V.prop
  let g := V.hom ≫ j
  have huv : U.hom.base u = g.base v := by
    change U.hom.base u = j.base (V.hom.base v)
    rw [hv, hu]
  obtain ⟨w, _, _⟩ := Scheme.Pullback.exists_preimage_pullback u v huv
  let p₁ := pullback.fst U.hom g
  let p₂ := pullback.snd U.hom g
  let e₁ :=
    (inverseImageComp R U.hom p₁).symm.app F ≪≫
      I[p₁].mapIso ((inverseImageIsoRestriction U.hom R).app F ≪≫ eU) ≪≫
      (inverseImageConstantIso p₁ R).app N
  let e₂ :=
    (inverseImageComp R g p₂).symm.app F ≪≫
      I[p₂].mapIso ((inverseImageComp R j V.hom).symm.app F ≪≫
        (inverseImageIsoRestriction V.hom R).app (I[j].obj F) ≪≫ eV) ≪≫
      (inverseImageConstantIso p₂ R).app M
  let join := e₁.symm ≪≫ (inverseImageCongr R (pullback.condition (f := U.hom) (g := g))).app F ≪≫ e₂
  exact ⟨U, hx, ⟨eU ≪≫ Const[U.left].mapIso (constantValueIso w join)⟩⟩

/-- The value of a scalar cokernel is the scalar cokernel of the original
locally constant value. -/
theorem IsEtaleLocallyConstantWithValue.scalarCokernel {F : ModuleSheaf X R}
    {M : ModuleCat.{u} R} (h : IsEtaleLocallyConstantWithValue F M) (r : R) :
    IsEtaleLocallyConstantWithValue (cokernel (r • 𝟙 F)) (cokernel (r • 𝟙 M)) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  have : Etale U.hom := U.prop
  exact ⟨U, hx, ⟨restrictionScalarCokernelIso U.hom r e⟩⟩

/-- Sheafified scalar extension of a constant sheaf is the constant sheaf
with the scalar extension of its value. -/
def constantSheafExtendScalarsIso {S : Type u} [CommRing S] (φ : R →+* S) (X : Scheme.{u}) :
    Const[X] ⋙ sheafExtendScalars φ X ≅
      ModuleCat.extendScalars φ ⋙ constantSheaf X.smallEtaleTopology (ModuleCat.{u} S) :=
  (((constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} R)).comp
    (sheafExtendRestrictScalarsAdj φ X)).ofNatIsoRight
      (scalarRestrictionSectionsIso (X := X) φ)).leftAdjointUniq
    ((ModuleCat.extendRestrictScalarsAdj φ).comp
      (constantSheafΓAdj X.smallEtaleTopology (ModuleCat.{u} S)))

/-- The value of sheafified scalar extension is the scalar extension of
the original locally constant value. -/
theorem IsEtaleLocallyConstantWithValue.extendScalars {S : Type u} [CommRing S]
    {F : ModuleSheaf X R} {M : ModuleCat.{u} R} (h : IsEtaleLocallyConstantWithValue F M)
    (φ : R →+* S) :
    IsEtaleLocallyConstantWithValue ((sheafExtendScalars φ X).obj F)
      ((ModuleCat.extendScalars φ).obj M) := by
  intro x
  obtain ⟨U, hx, ⟨e⟩⟩ := h x
  have : Etale U.hom := U.prop
  exact ⟨U, hx, ⟨(sheafExtendScalarsPullbackIso φ U.hom).app F ≪≫
    (sheafExtendScalars φ U.left).mapIso e ≪≫ (constantSheafExtendScalarsIso φ U.left).app M⟩⟩

end Langlands.Cohomology

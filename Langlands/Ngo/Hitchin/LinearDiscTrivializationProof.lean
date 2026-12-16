import Langlands.Ngo.Hitchin.JetInterpolation
import Langlands.AlgebraicGeometry.FreeSectionPullback
import Langlands.AlgebraicGeometry.Picard.RigidifiedPullbackProofs
import Mathlib.AlgebraicGeometry.AffineSpace
import Mathlib.CategoryTheory.Comma.Over.Pullback
import Mathlib.RingTheory.PowerSeries.Inverse

/-! # Local coordinates for a linear coefficient scheme on a formal disc -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry
open Langlands.Scheme.Modules
open Langlands.SchemeModule.RigidifiedModule (compHom compHom_assoc)

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.Ngo.Hitchin
namespace LinearDisc

variable {Y D : Scheme.{u}}

/-- One member of the free cover suffices on a local spectrum. -/
lemma freeOnLocal {R : CommRingCat.{u}} [IsLocalRing R] (d : Spec R ⟶ Y)
    {M : Y.Modules} {n : ℕ} (h : IsLocallyFreeOfRank M n) :
    Nonempty (SheafOfModules.free (R := (Spec R).ringCatSheaf) (ULift.{u} (Fin n)) ≅
      (Scheme.Modules.pullback d).obj M) := by
  obtain ⟨q, hq, hn⟩ := h
  have hcov : iSup q.X = ⊤ := (_root_.Opens.coversTop_iff Y q.X).mp q.coversTop
  have hx : d (IsLocalRing.closedPoint R) ∈ iSup q.X := by rw [hcov]; trivial
  obtain ⟨i, hi⟩ := TopologicalSpace.Opens.mem_iSup.mp hx
  let U : Y.Opens := q.X i
  have hU : Set.range d ⊆ Set.range U.ι := by
    rw [Scheme.Opens.range_ι]
    rintro _ ⟨x, rfl⟩
    exact ((IsLocalRing.specializes_closedPoint x).map d.continuous).mem_open U.isOpen hi
  let l := IsOpenImmersion.lift U.ι d hU
  have hl : l ≫ U.ι = d := IsOpenImmersion.lift_fac _ _ _
  let I := ULift.{u} (Fin n)
  let a : I ≃ (q.generators i).I := Equiv.ulift.trans (hn i).some.symm
  have : IsIso (q.generators i).π := hq.isIso i
  let e : SheafOfModules.free (R := Y.ringCatSheaf.over U) I ≅ M.over U :=
    (SheafOfModules.freeFunctor (R := Y.ringCatSheaf.over U)).mapIso a.toIso ≪≫
      asIso (q.generators i).π
  let e' : SheafOfModules.free (R := U.toScheme.ringCatSheaf) I ≅
      (Scheme.Modules.pullback U.ι).obj M :=
    SheafOfModules.mapFreeIso (Scheme.Modules.overEquiv U).functor I
      (U.sheafOfModulesEquivOverUnit Y.ringCatSheaf).symm ≪≫
    (Scheme.Modules.overEquiv U).functor.mapIso e ≪≫
    (Scheme.Modules.overFunctorEquiv U).app M ≪≫
    (Scheme.Modules.restrictFunctorIsoPullback U.ι).app M
  exact ⟨globalFreePullbackIso l e' ≪≫ (Scheme.Modules.pullbackComp l U.ι).app M ≪≫
    (Scheme.Modules.pullbackCongr hl).app M⟩

variable (M : Y.Modules) {T T' T'' : Over Y}

/-- At the top open the restriction in `PulledSection.map` is the identity. -/
lemma map_eq (g : T' ⟶ T) (s : PulledSection M T) :
    PulledSection.map M g s = (compHom g.left T.hom T'.hom g.w M).app ⊤
      (sectionPullback g.left ((Scheme.Modules.pullback T.hom).obj M) ⊤ s) := by
  unfold PulledSection.map
  rw [sectionPullbackLE_self]
  rfl

/-- Change of test scheme is semilinear on pulled sections. -/
def mapLinear (g : T' ⟶ T) :
    PulledSection M T →ₛₗ[g.left.appTop.hom] PulledSection M T' where
  toFun := PulledSection.map M g
  map_add' s t := by simp only [map_eq, map_add]
  map_smul' r s := by
    rw [map_eq, map_eq, LinearMap.map_smulₛₗ, Scheme.Modules.Hom.app_smul]
    rfl

/-- The comparison with direct pullback respects composition of test morphisms. -/
lemma map_comp (g : T'' ⟶ T') (f : T' ⟶ T) (s : PulledSection M T) :
    PulledSection.map M g (PulledSection.map M f s) = PulledSection.map M (g ≫ f) s := by
  rw [map_eq, map_eq, map_eq, sectionPullback_naturality]
  have h := compHom_assoc g.left f.left T.hom (g.left ≫ f.left) T'.hom T''.hom
    rfl f.w (Over.w (g ≫ f)) g.w M
  rw [Langlands.SchemeModule.RigidifiedModule.compHom_rfl] at h
  let N := (Scheme.Modules.pullback T.hom).obj M
  let w := sectionPullback g.left ((Scheme.Modules.pullback f.left).obj N) (f.left ⁻¹ᵁ ⊤)
    (sectionPullback f.left N ⊤ s)
  exact (congrArg (fun k => k.app ⊤ w) h.symm).trans
    (congrArg (fun z => (compHom (g ≫ f).left T.hom T''.hom (g ≫ f).w M).app ⊤ z)
      (sectionPullback_comp g.left f.left N ⊤ s))

section Basis

variable {M} {n : ℕ} {B : Over Y}
  (e : SheafOfModules.free (R := B.left.ringCatSheaf) (ULift.{u} (Fin n)) ≅
    (Scheme.Modules.pullback B.hom).obj M)

/-- Pull a frame along a morphism over the base and compose the pullbacks. -/
def frame (g : T ⟶ B) :
    SheafOfModules.free (R := T.left.ringCatSheaf) (ULift.{u} (Fin n)) ≅
      (Scheme.Modules.pullback T.hom).obj M :=
  globalFreePullbackIso g.left e ≪≫ (Scheme.Modules.pullbackComp g.left B.hom).app M ≪≫
    (Scheme.Modules.pullbackCongr g.w).app M

/-- The sections of the pulled frame, indexed by `Fin n`. -/
def basis (g : T ⟶ B) : Module.Basis (Fin n) Γ(T.left, ⊤) (PulledSection M T) :=
  (globalSectionBasis (frame e g) ⊤).reindex Equiv.ulift

lemma basis_apply (g : T ⟶ B) (j : Fin n) :
    basis e g j = PulledSection.map M g (globalSectionBasis e ⊤ (ULift.up j)) := by
  rw [basis, Module.Basis.reindex_apply, map_eq, sectionPullback_globalSectionBasis]
  rw [globalSectionBasis_apply, globalSectionBasis_apply]
  rfl

lemma basis_natural (g : T' ⟶ T) (f : T ⟶ B) (s : PulledSection M T) (j : Fin n) :
    (basis e (g ≫ f)).equivFun (PulledSection.map M g s) j =
      g.left.appTop ((basis e f).equivFun s j) := by
  apply Langlands.Shimura.HodgeDeterminant.repr_semilinear_basis g.left.appTop.hom
    (mapLinear M g) (basis e f) (basis e (g ≫ f)) _ s j
  intro i
  rw [basis_apply, basis_apply]
  exact map_comp M g f _

end Basis

section Points

variable (d : D ⟶ Y) {ι : Type u} {E : ι → Y.Modules} {C : Over Y} (L : LinearStructure C E)
    {r : ι → ℕ} (e : ∀ i, SheafOfModules.free (R := D.ringCatSheaf) (ULift.{u} (Fin (r i))) ≅
      (Scheme.Modules.pullback d).obj (E i))

/-- Regard the structure map of a test scheme over `D` as a morphism over `Y`. -/
def toBase (S : Over D) : (Over.map d).obj S ⟶ Over.mk d := Over.homMk S.hom rfl

/-- A point over `D` has one coordinate function for each basis vector of each summand. -/
def pointEquiv (S : Over D) :
    (S ⟶ (Over.pullback d).obj C) ≃ ((Σ i, Fin (r i)) → Γ(S.left, ⊤)) :=
  ((Over.mapPullbackAdj d).homEquiv S C).symm.trans <|
    (L.equiv ((Over.map d).obj S)).trans <|
      (Equiv.piCongrRight fun i =>
        (basis (B := Over.mk d) (M := E i) (e i) (toBase d S)).equivFun.toEquiv).trans
        (Equiv.piCurry (fun i (_ : Fin (r i)) => Γ(S.left, ⊤))).symm

lemma pointEquiv_natural {S S' : Over D} (g : S' ⟶ S) (x : S ⟶ (Over.pullback d).obj C)
    (j : Σ i, Fin (r i)) :
    pointEquiv d L e S' (g ≫ x) j = g.left.appTop (pointEquiv d L e S x j) := by
  obtain ⟨i, k⟩ := j
  have hg : (Over.map d).map g ≫ toBase d S = toBase d S' := by
    apply Over.OverMorphism.ext
    exact g.w
  change (basis (B := Over.mk d) (M := E i) (e i) (toBase d S')).equivFun
    (L.equiv _ (((Over.mapPullbackAdj d).homEquiv S' C).symm (g ≫ x)) i) k = _
  rw [Adjunction.homEquiv_naturality_left_symm, L.natural, ← hg]
  exact basis_natural (B := Over.mk d) (M := E i) (e i) ((Over.map d).map g) (toBase d S) _ k

end Points

section Affine

variable {J : Type u}

/-- The affine space universal property in the over category. -/
def affineEquiv (S : Over D) :
    (S ⟶ Over.mk (𝔸(J; D) ↘ D)) ≃ (J → Γ(S.left, ⊤)) where
  toFun f j := f.left.appTop (AffineSpace.coord D j)
  invFun v := Over.homMk (AffineSpace.homOfVector S.hom v) (AffineSpace.homOfVector_over _ _)
  left_inv f := by
    apply Over.OverMorphism.ext
    apply AffineSpace.hom_ext
    · exact (AffineSpace.homOfVector_over _ _).trans f.w.symm
    · exact AffineSpace.homOfVector_appTop_coord _ _
  right_inv v := funext (AffineSpace.homOfVector_appTop_coord S.hom v)

/-- Natural coordinates identify the representing scheme over the base with affine space. -/
def isoOfCoordinates (P : Over D) (c : ∀ S : Over D, (S ⟶ P) ≃ (J → Γ(S.left, ⊤)))
    (hc : ∀ {S S' : Over D} (g : S' ⟶ S) (x : S ⟶ P) (j : J),
      c S' (g ≫ x) j = g.left.appTop (c S x j)) : P ≅ Over.mk (𝔸(J; D) ↘ D) := by
  let f := (affineEquiv P).symm (c P (𝟙 P))
  have hf : IsIso f := by
    apply isIso_of_yoneda_map_bijective
    intro S
    have h : (fun x : S ⟶ P => x ≫ f) = (c S).trans (affineEquiv S).symm := by
      funext x
      apply (affineEquiv S).injective
      rw [Equiv.trans_apply, Equiv.apply_symm_apply]
      funext j
      change x.left.appTop (affineEquiv P f j) = c S x j
      rw [show affineEquiv P f = _ from (affineEquiv P).apply_symm_apply (c P (𝟙 P)),
        ← hc x (𝟙 P) j, Category.comp_id]
    rw [h]
    exact Equiv.bijective _
  exact asIso f

end Affine
end LinearDisc

open LinearDisc

/-- Linear coefficient schemes admit coordinates over every formal disc. -/
theorem linearDiscTrivialization : LinearDiscTrivializationStatement.{u} := by
  intro k _ X ι E r hr C hC K _ t δ
  obtain ⟨L⟩ := hC
  let d := δ.toCurve
  let R := CommRingCat.of (PowerSeries K)
  let J := Σ i, Fin (r i)
  have : IsLocalRing R := inferInstanceAs (IsLocalRing (PowerSeries K))
  let e := fun i => (freeOnLocal d (hr i)).some
  let a := isoOfCoordinates ((Over.pullback d).obj C) (pointEquiv d L e)
    (pointEquiv_natural d L e)
  refine ⟨⟨(Over.forget (Spec R)).mapIso a ≪≫ AffineSpace.SpecIso J R, ?_⟩⟩
  change (a.hom.left ≫ (AffineSpace.SpecIso J R).hom) ≫
      Spec.map (CommRingCat.ofHom (MvPolynomial.C (σ := J) (R := R))) = _
  rw [← AffineSpace.SpecIso_inv_over, Category.assoc, Iso.hom_inv_id_assoc]
  exact a.hom.w

end Langlands.Ngo.Hitchin

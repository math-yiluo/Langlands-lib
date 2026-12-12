import Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
import Langlands.Geometry.LambdaAdicPointCoefficientTrace
import WeilConjectures.TraceFormula.CategoricalTrace

/-! # The λ-adic trace of the ordinary stalk operator -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory MonoidalCategory
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open EtaleDerivedSections EtaleInverseImage LambdaAdicRealization
open Langlands.Shimura.Coefficients
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] boundedConstructibleBraiding

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "U[" f "]" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f
local notation "UComp[" f ", " g "]" =>
  boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g

/-- The stalk operator of the two ordinary pullback maps at a fixed point of the twist. -/
def ordinaryLocalOperator {X Y : SeparatedFiniteType Ω}
    (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base) {M : Realized ℓ X.base.left}
    (φ : (U[F]).obj M ⟶ M) (v : (U[d]).obj M ⟶ (U[f]).obj M)
    (y : RationalPoint Y.base) (h : y ≫ f = (y ≫ d) ≫ F) :
    (U[y ≫ f]).obj M ⟶ (U[y ≫ f]).obj M :=
  eqToHom (congrArg (fun q => (U[q]).obj M) h) ≫
    (UComp[y ≫ d, F]).hom.app M ≫ (U[y ≫ d]).map φ ≫
    (UComp[y, d]).hom.app M ≫ (U[y]).map v ≫ (UComp[y, f]).inv.app M

variable {𝒪 K : Type u} [CommRing 𝒪] [IsLocalRing 𝒪] [Field K] [Algebra 𝒪 K]
  {A : CoefficientPresentation ℓ 𝒪 K}

section Realization

variable (D : RealizationData A (Ω := Ω))

private def pullbackSystemComp {X Y Z : SeparatedFiniteType Ω}
    (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base) (S : LisseSystems 𝒪 X.base.left) :
    (D.pull (f ≫ g).left).obj S ≅ (D.pull f.left).obj ((D.pull g.left).obj S) :=
  (ObjectProperty.fullyFaithfulι _).preimageIso
    (Functor.isoWhiskerLeft S.obj (inverseImageComp 𝒪 g.left f.left).symm ≪≫
      (Functor.associator _ _ _).symm)

private def pullbackSystemCongr {X Y : SeparatedFiniteType Ω}
    {f g : Y.base ⟶ X.base} (h : f = g) (S : LisseSystems 𝒪 X.base.left) :
    (D.pull f.left).obj S ⟶ (D.pull g.left).obj S :=
  eqToHom (congrArg (fun q : Y.base ⟶ X.base => (D.pull q.left).obj S) h)

private theorem pullbackSystemCongr_hom {X Y : SeparatedFiniteType Ω}
    {f g : Y.base ⟶ X.base} (h : f = g) (S : LisseSystems 𝒪 X.base.left) :
    (pullbackSystemCongr D h S).hom = Functor.whiskerLeft S.obj
      (inverseImageCongr 𝒪 (congrArg Over.Hom.left h)).hom := by
  subst g
  simp [pullbackSystemCongr, inverseImageCongr_refl]
  rfl

private theorem pullbackIso_congr {X Y : SeparatedFiniteType Ω}
    {f g : Y.base ⟶ X.base} (h : f = g) (S : LisseSystems 𝒪 X.base.left) :
    eqToHom (congrArg (fun q : Y.base ⟶ X.base => (U[q]).obj ((D.realize X).obj S)) h) ≫
        (D.pullbackIso g).hom.app S =
      (D.pullbackIso f).hom.app S ≫ (D.realize Y).map (pullbackSystemCongr D h S) := by
  subst g
  simp [pullbackSystemCongr]

private theorem pullbackCoefficient_comp {X Y Z : SeparatedFiniteType Ω}
    (f : Z.base ⟶ Y.base) (g : Y.base ⟶ X.base)
    {S : LisseSystems 𝒪 X.base.left} {T : LisseSystems 𝒪 Y.base.left}
    (a : (D.pull g.left).obj S ⟶ T) :
    (UComp[f, g]).hom.app ((D.realize X).obj S) ≫ (U[f]).map (D.pullbackCoefficient g a) ≫
        (D.pullbackIso f).hom.app T = (D.pullbackIso (f ≫ g)).hom.app S ≫
      (D.realize Z).map ((pullbackSystemComp D f g S).hom ≫ (D.pull f.left).map a) := by
  have h := (D.pullbackIso f).hom.naturality a
  change (U[f]).map ((D.realize Y).map a) ≫ (D.pullbackIso f).hom.app T =
    (D.pullbackIso f).hom.app _ ≫ (D.realize Z).map ((D.pull f.left).map a) at h
  simp only [RealizationData.pullbackCoefficient, Functor.map_comp, Category.assoc]
  rw [h, ← reassoc_of% D.pullbackComp f g S]
  rfl

set_option maxHeartbeats 850000 in
private theorem pullbackMap_comp {X Y Z : SeparatedFiniteType Ω}
    (y : Z.base ⟶ Y.base) (d f : Y.base ⟶ X.base) (S : LisseSystems 𝒪 X.base.left)
    (v : (D.pull d.left).obj S ⟶ (D.pull f.left).obj S) :
    (UComp[y, d]).hom.app ((D.realize X).obj S) ≫ (U[y]).map (D.pullbackMap d f v) ≫
        (UComp[y, f]).inv.app ((D.realize X).obj S) ≫ (D.pullbackIso (y ≫ f)).hom.app S ≫
        (D.realize Z).map (pullbackSystemComp D y f S).hom =
      (D.pullbackIso (y ≫ d)).hom.app S ≫
        (D.realize Z).map ((pullbackSystemComp D y d S).hom ≫ (D.pull y.left).map v) := by
  have hf : (UComp[y, f]).inv.app ((D.realize X).obj S) ≫
      (D.pullbackIso (y ≫ f)).hom.app S ≫ (D.realize Z).map (pullbackSystemComp D y f S).hom =
      (U[y]).map ((D.pullbackIso f).hom.app S) ≫ (D.pullbackIso y).hom.app _ := by
    have hc : (D.pullbackIso (y ≫ f)).hom.app S ≫
        (D.realize Z).map (pullbackSystemComp D y f S).hom =
      (UComp[y, f]).hom.app ((D.realize X).obj S) ≫
        (U[y]).map ((D.pullbackIso f).hom.app S) ≫ (D.pullbackIso y).hom.app _ :=
      D.pullbackComp y f S
    rw [hc, Iso.inv_hom_id_app_assoc]
  have hv : (U[y]).map (D.pullbackMap d f v) ≫ (U[y]).map ((D.pullbackIso f).hom.app S) =
      (U[y]).map (D.pullbackCoefficient d v) := by
    have hid := Iso.inv_hom_id_app (D.pullbackIso f) S
    change (D.pullbackIso f).inv.app S ≫ (D.pullbackIso f).hom.app S =
      𝟙 ((D.realize Y).obj ((D.pull f.left).obj S)) at hid
    rw [RealizationData.pullbackMap, ← Functor.map_comp, Category.assoc, hid, Category.comp_id]
  rw [hf, reassoc_of% hv]
  exact pullbackCoefficient_comp D y d v

end Realization

section LocalTrace

variable {X Y : SeparatedFiniteType Ω} (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base)
  (D : RealizationData A (Ω := Ω)) (S : LisseSystems 𝒪 X.base.left)
  (φ : (D.pull F.left).obj S ⟶ S) (v : (D.pull d.left).obj S ⟶ (D.pull f.left).obj S)
  (y : RationalPoint Y.base) (h : y ≫ f = (y ≫ d) ≫ F)

local notation "pt" => SeparatedFiniteType.of (point Ω)

private def pointLocalCoefficient :
    (D.pull y.left).obj ((D.pull f.left).obj S) ⟶ (D.pull y.left).obj ((D.pull f.left).obj S) :=
  (pullbackSystemComp D (Z := pt) y f S).inv ≫ pullbackSystemCongr D h S ≫
    (pullbackSystemComp D (Z := pt) (y ≫ d) F S).hom ≫ (D.pull (y ≫ d).left).map φ ≫
    (pullbackSystemComp D (Z := pt) y d S).hom ≫ (D.pull y.left).map v

private theorem pointLocalCoefficient_sections :
    Functor.whiskerRight (pointLocalCoefficient f d F D S φ v y h).hom (sections (Spec (.of Ω)) 𝒪) =
      localOperator φ.hom v.hom y.left (congrArg Over.Hom.left h) := by
  unfold pointLocalCoefficient localOperator inverseImageSquare projectionInverseImageIso
  simp only [ObjectProperty.FullSubcategory.comp_hom, pullbackSystemComp, pullbackSystemCongr_hom,
    Functor.FullyFaithful.preimageIso_hom, Functor.FullyFaithful.preimageIso_inv]
  apply congrArg (fun m => Functor.whiskerRight m (sections (Spec (.of Ω)) 𝒪))
  apply NatTrans.ext
  funext n
  have hφ : ((D.pull (y ≫ d).left).map φ).hom.app n =
      (Functor.whiskerRight φ.hom (inverseImage (y ≫ d).left 𝒪)).app n := rfl
  have hv : ((D.pull y.left).map v).hom.app n =
      (Functor.whiskerRight v.hom (inverseImage y.left 𝒪)).app n := rfl
  simp only [ObjectProperty.homMk_hom, Iso.trans_hom,
    Iso.trans_inv, Iso.symm_inv, Iso.symm_hom, NatTrans.comp_app, Functor.whiskerLeft_app,
    Functor.isoWhiskerLeft_hom, Functor.isoWhiskerLeft_inv, Functor.associator_hom_app,
    Functor.associator_inv_app, Category.id_comp, Category.assoc]
  rw [hφ, hv]
  simp only [Over.comp_left, ObjectProperty.ι_obj]
  exact Category.id_comp _

/-- For maps of realized lisse systems, the two ordinary pullback maps induce
on the stalk the scalar extension of the geometric λ-adic local operator. -/
def OrdinaryLocalOperatorTraceStatement [IsSepClosed Ω]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω)) (S : LisseSystems 𝒪 X.base.left)
    (φ : (B.realization.pull F.left).obj S ⟶ S)
    (v : (B.realization.pull d.left).obj S ⟶ (B.realization.pull f.left).obj S)
    (y : RationalPoint Y.base) (h : y ≫ f = (y ≫ d) ≫ F) : Prop :=
  let D := B.realization
  let Q := (U[y ≫ f]).obj ((D.realize X).obj S)
  letI : HasRightDual Q := (nonempty_hasRightDual_point ℓ Ω Q).some
  categoricalTrace (ordinaryLocalOperator f d F (D.pullbackCoefficient F φ)
    (D.pullbackMap d f v) y h) = padicAlgClUnitEndRingHom ℓ (point Ω)
      (A.embedding (lambdaTrace K (localOperator φ.hom v.hom y.left (congrArg Over.Hom.left h))))

set_option maxHeartbeats 1000000 in
/-- Coherence of pullback realizes the two coefficient maps at the point.
The degree-zero trace comparison then gives the λ-adic local trace. -/
theorem ordinaryLocalOperatorTrace [IsSepClosed Ω]
    (B : ComparisonData.{u, wX, wC, wR} A (Ω := Ω)) (S : LisseSystems 𝒪 X.base.left)
    (φ : (B.realization.pull F.left).obj S ⟶ S)
    (v : (B.realization.pull d.left).obj S ⟶ (B.realization.pull f.left).obj S)
    (y : RationalPoint Y.base) (h : y ≫ f = (y ≫ d) ≫ F) :
    OrdinaryLocalOperatorTraceStatement (X := X) (Y := Y) f d F B S φ v y h := by
  let D := B.realization
  let Q := (U[y ≫ f]).obj ((D.realize X).obj S)
  let S' := (D.pull y.left).obj ((D.pull f.left).obj S)
  let Q' : Dᵇc((point Ω).left)⟦Profinite.padicAlgClRingObj ℓ⟧ := (D.realize pt).obj S'
  let : HasRightDual Q := (nonempty_hasRightDual_point ℓ Ω Q).some
  let : HasRightDual Q' := (nonempty_hasRightDual_point ℓ Ω Q').some
  let a := pointLocalCoefficient f d F D S φ v y h
  let e : Q ≅ Q' := (D.pullbackIso (X := X) (Y := pt) (y ≫ f)).app S ≪≫
    (D.realize pt).mapIso (pullbackSystemComp D (X := X) (Y := Y) (Z := pt) y f S)
  let u : Q ⟶ Q :=
    ordinaryLocalOperator (X := X) (Y := Y) f d F
      (D.pullbackCoefficient (X := X) (Y := X) F φ)
      (D.pullbackMap (X := X) (Y := X) (Z := Y) d f v) y h
  have hu : u ≫ e.hom = e.hom ≫ (D.realize pt).map a := by
    simp only [u, ordinaryLocalOperator, e, Iso.trans_hom, Iso.app_hom, Functor.mapIso_hom,
      Category.assoc]
    rw [pullbackMap_comp D (X := X) (Y := Y) (Z := pt) y d f S v,
      reassoc_of% pullbackCoefficient_comp D (X := X) (Y := X) (Z := pt) (y ≫ d) F φ,
      reassoc_of% pullbackIso_congr D (X := X) (Y := pt) h S]
    simp only [a, pointLocalCoefficient, Functor.map_comp, Category.assoc]
    rw [← (D.realize pt).map_comp_assoc (pullbackSystemComp D (Z := pt) y f S).hom
      (pullbackSystemComp D (Z := pt) y f S).inv, Iso.hom_inv_id]
    simp only [CategoryTheory.Functor.map_id, Category.id_comp]
  change categoricalTrace u = _
  calc
    categoricalTrace u = categoricalTrace (e.inv ≫ u ≫ e.hom) :=
      (categoricalTrace_conj e u).symm
    _ = categoricalTrace ((D.realize pt).map a) := by rw [hu, Iso.inv_hom_id_assoc]
    _ = _ := by
      have ht := realizedPointCoefficientTrace B S' a
      unfold RealizedPointCoefficientTraceStatement at ht
      rw [pointLocalCoefficient_sections] at ht
      exact ht

end LocalTrace

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

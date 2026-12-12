import Langlands.Geometry.EtaleFrobeniusOrdinaryStalk
import Langlands.Geometry.EtaleFrobeniusCorrespondencePackage
import WeilConjectures.SmoothPurity.EtaleUpperShriek

/-! # The contracting stalk of the realized Frobenius correspondence -/

noncomputable section

universe u wX wC wR

namespace Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

open _root_.AlgebraicGeometry CategoryTheory Limits
open _root_.AlgebraicGeometry.ProEtale
open _root_.AlgebraicGeometry.ProEtale.CondensedRing
open LambdaAdicRealization EtaleTorsorTrace Langlands.Shimura.Coefficients
open scoped CategoryTheory.Functor CategoryTheory.Obj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

variable {Ω : Type u} [Field Ω] {ℓ : ℕ} [Fact ℓ.Prime]
  [Fact (ringChar Ω).Prime] [Fact (ringChar Ω ≠ ℓ)]

local notation "U[" f "]" => boundedConstructibleUpperStar (Profinite.padicAlgClRingObj ℓ) ℓ f
local notation "UComp[" f ", " g "]" =>
  boundedConstructibleUpperStarComp (Profinite.padicAlgClRingObj ℓ) ℓ f g
local notation "H[" f "]" => boundedConstructibleUpperShriek ℓ f
local notation "HAdj[" f "]" => boundedConstructibleUpperShriekAdjunction ℓ f

/-- The exceptional comparison followed by the identity comparison on a fibre that is a point. -/
def pointFibreCounit {X Y : SeparatedFiniteType Ω}
    (g : Y.base ⟶ X.base) (z : RationalPoint Y.base)
    (sq : IsPullback z (𝟙 (point Ω)) g (z ≫ g)) (M : Realized ℓ X.base.left) :
    (U[z]).obj ((H[g]).obj M) ⟶ (U[z ≫ g]).obj M :=
  haveI := isIso_boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq
  (HAdj[𝟙 (point Ω)]).homEquiv _ _
      ((asIso (boundedConstructibleLowerShriekBaseChange_padicAlgCl ℓ sq)).inv.app
        ((H[g]).obj M) ≫ (U[z ≫ g]).map ((HAdj[g]).counit.app M)) ≫
    (boundedConstructibleUpperShriekId ℓ (point Ω)).hom.app _

/-- The compatibility needed on a reduced point fibre of the open restriction
of an étale exceptional leg. The purity map on that fibre induces the ordinary
composition comparison. -/
def EtaleFibrePurityStatement {X Y Z : SeparatedFiniteType Ω}
    (f : Y.base ⟶ X.base) [Etale f.left] (j : Z.base ⟶ Y.base)
    [hOpen : IsOpenImmersion j.left]
    (z : RationalPoint Z.base)
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    (M : Realized ℓ X.base.left) : Prop :=
  (U[z]).map ((U[j]).map ((boundedConstructibleUpperStarIsoUpperShriekOfEtale ℓ f).hom.app M) ≫
    (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app ((H[f]).obj M) ≫
    (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f).inv.app M) ≫
    pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
  (U[z]).map ((UComp[j, f]).inv.app M) ≫ (UComp[z, j ≫ f]).inv.app M

private theorem ordinaryLocalOperator_factor {X Y : SeparatedFiniteType Ω}
    (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base) {M : Realized ℓ X.base.left}
    (φ : (U[F]).obj M ⟶ M) (v : (U[d]).obj M ⟶ (U[f]).obj M)
    (y : RationalPoint Y.base) (h : y ≫ f = (y ≫ d) ≫ F) :
    ordinaryLocalOperator f d F φ v y h =
      eqToHom (congrArg (fun q => (U[q]).obj M) (h.trans (Category.assoc y d F))) ≫
        (UComp[y, d ≫ F]).hom.app M ≫
        (U[y]).map ((UComp[d, F]).hom.app M ≫ (U[d]).map φ ≫ v) ≫
        (UComp[y, f]).inv.app M := by
  unfold ordinaryLocalOperator
  simp only [Functor.map_comp, Category.assoc]
  conv_rhs =>
    rw [← eqToHom_trans (congrArg (fun q => (U[q]).obj M) h)
      (congrArg (fun q => (U[q]).obj M) (Category.assoc y d F))]
  simp only [Category.assoc]
  have hn := (UComp[y, d]).hom.naturality φ
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% boundedConstructibleUpperStarComp_assoc_app _ ℓ y d F M, reassoc_of% hn]

private theorem pullbackMap_assoc {X Y Z : SeparatedFiniteType Ω}
    (f g : Y.base ⟶ X.base) (j : Z.base ⟶ Y.base) (z : RationalPoint Z.base)
    {M : Realized ℓ X.base.left} (v : (U[g]).obj M ⟶ (U[f]).obj M) :
    eqToHom (congrArg (fun q => (U[q]).obj M) (Category.assoc z j g)) ≫
      (UComp[z, j ≫ g]).hom.app M ≫ (U[z]).map ((UComp[j, g]).hom.app M) ≫
      (U[z]).map ((U[j]).map v) ≫
      (U[z]).map ((UComp[j, f]).inv.app M) ≫ (UComp[z, j ≫ f]).inv.app M =
    (UComp[z ≫ j, g]).hom.app M ≫ (U[z ≫ j]).map v ≫ (UComp[z ≫ j, f]).inv.app M ≫
      eqToHom (congrArg (fun q => (U[q]).obj M) (Category.assoc z j f)) := by
  have he :
      (UComp[z, j]).hom.app ((U[f]).obj M) ≫
        (U[z]).map ((UComp[j, f]).inv.app M) ≫ (UComp[z, j ≫ f]).inv.app M =
      (UComp[z ≫ j, f]).inv.app M ≫
        eqToHom (congrArg (fun q => (U[q]).obj M) (Category.assoc z j f)) := by
    apply (cancel_epi ((UComp[z ≫ j, f]).hom.app M)).1
    simp only [Iso.hom_inv_id_app_assoc]
    have h := boundedConstructibleUpperStarComp_assoc_app _ ℓ z j f M
    have h' := congrArg (fun a => a ≫ (U[z]).map ((UComp[j, f]).inv.app M) ≫
      (UComp[z, j ≫ f]).inv.app M) h
    simp only [Category.assoc, ← (U[z]).map_comp_assoc, Iso.hom_inv_id_app] at h'
    rw [(U[z]).map_id, Category.id_comp, Iso.hom_inv_id_app] at h'
    simp only [Category.comp_id] at h'
    exact h'
  have hn := (UComp[z, j]).hom.naturality v
  simp only [Functor.comp_map] at hn
  rw [← reassoc_of% boundedConstructibleUpperStarComp_assoc_app _ ℓ z j g M,
    ← reassoc_of% hn, he]

section RestrictedMap

/-- The correspondence formed by restricting the twisted coefficient map along the open `j`. -/
def restrictedTwist {X Y Z : SeparatedFiniteType Ω}
    (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base)
    (j : Z.base ⟶ Y.base) [hOpen : IsOpenImmersion j.left] {M : Realized ℓ X.base.left}
    (φ : (U[F]).obj M ⟶ M) (v : (U[d]).obj M ⟶ (U[f]).obj M)
    (τ : (U[f]).obj M ⟶ (H[f]).obj M) :
    Correspondence ℓ (X := X.base) M where
  C := Z.base
  c₁ := j ≫ f
  c₂ := j ≫ (d ≫ F)
  u := (UComp[j, d ≫ F]).hom.app M ≫
    (U[j]).map ((UComp[d, F]).hom.app M ≫ (U[d]).map φ ≫ v ≫ τ) ≫
    (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app ((H[f]).obj M) ≫
    (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f).inv.app M

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
set_option maxHeartbeats 200000 in
/-- On a reduced point fibre of the open restriction, a normalized map from ordinary to exceptional pullback
identifies the restricted stalk map with the ordinary operator via associativity
of the composite with the first leg. -/
theorem restrictedStalkMap_eq_ordinaryLocalOperator
    {X Y Z : SeparatedFiniteType Ω}
    (f d : Y.base ⟶ X.base) (F : X.base ⟶ X.base)
    (j : Z.base ⟶ Y.base) [IsOpenImmersion j.left] {M : Realized ℓ X.base.left}
    (φ : (U[F]).obj M ⟶ M) (v : (U[d]).obj M ⟶ (U[f]).obj M)
    (τ : (U[f]).obj M ⟶ (H[f]).obj M)
    (z : RationalPoint Z.base) (hz : z ≫ (j ≫ f) = z ≫ (j ≫ (d ≫ F)))
    (sq : IsPullback z (𝟙 (point Ω)) (j ≫ f) (z ≫ (j ≫ f)))
    (hε : (U[z]).map ((U[j]).map τ ≫
      (boundedConstructibleUpperShriekIsoUpperStar_padicAlgCl ℓ j).inv.app ((H[f]).obj M) ≫
      (boundedConstructibleUpperShriekComp_padicAlgCl ℓ j f).inv.app M) ≫
      pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M =
      (U[z]).map ((UComp[j, f]).inv.app M) ≫ (UComp[z, j ≫ f]).inv.app M) :
    let y := z ≫ j
    let h₁ := Category.assoc z j f
    let h₂ := (Category.assoc y d F).trans (Category.assoc z j (d ≫ F))
    let hy := h₁.trans (hz.trans h₂.symm)
    let e := eqToHom (congrArg (fun q : RationalPoint X.base => (U[q]).obj M) h₁)
    e ≫ Correspondence.restrictedStalkMap
        (c := restrictedTwist (ℓ := ℓ) (X := X) (Y := Y) (Z := Z) f d F j φ v τ)
        (y := z) hz sq =
      ordinaryLocalOperator (ℓ := ℓ) (X := X) (Y := Y) f d F φ v y hy ≫ e := by
  intro y h₁ h₂ hy e
  let stalk (q : RationalPoint X.base) := (U[q]).obj M
  change e ≫ eqToHom (congrArg stalk hz) ≫ (UComp[z, j ≫ (d ≫ F)]).hom.app M ≫
      (U[z]).map (restrictedTwist (ℓ := ℓ) (X := X) (Y := Y) (Z := Z) f d F j φ v τ).u ≫
      pointFibreCounit (ℓ := ℓ) (X := X) (Y := Z) (j ≫ f) z sq M = _
  rw [ordinaryLocalOperator_factor (ℓ := ℓ) (X := X) (Y := Y) f d F φ v y hy]
  simp only [(U[z]).map_comp, Category.assoc] at hε
  simp only [restrictedTwist, (U[z]).map_comp, (U[j]).map_comp, (U[y]).map_comp,
    Category.assoc]
  rw [hε]
  let h₀ : y ≫ f = y ≫ (d ≫ F) := hy.trans (Category.assoc y d F)
  have hs : e ≫ eqToHom (congrArg stalk hz) = eqToHom (congrArg stalk h₀) ≫
      eqToHom (congrArg stalk (Category.assoc z j (d ≫ F))) := by
    simp only [e, eqToHom_trans]
  rw [reassoc_of% hs]
  have hp := pullbackMap_assoc (ℓ := ℓ) (X := X) (Y := Y) (Z := Z) f (d ≫ F) j z
    ((UComp[d, F]).hom.app M ≫ (U[d]).map φ ≫ v)
  simp only [Functor.map_comp, Category.assoc] at hp
  rw [hp]

end RestrictedMap

section Package

variable {X : Scheme.{u}} (s : X ⟶ Spec (.of Ω)) {Γ : Type u} [Group Γ]
  (P : Action X.Etale Γ) [IsFinite P.V.hom]
  [LocallyOfFiniteType (Over.mk s).hom] [QuasiCompact (Over.mk s).hom] [IsSeparated (Over.mk s).hom]

local instance : LocallyOfFiniteType (packageSupport s P).hom :=
  haveI : LocallyOfFiniteType s := ‹LocallyOfFiniteType (Over.mk s).hom›
  inferInstanceAs (LocallyOfFiniteType (P.V.hom ≫ s))

local instance : QuasiCompact (packageSupport s P).hom :=
  haveI : QuasiCompact s := ‹QuasiCompact (Over.mk s).hom›
  inferInstanceAs (QuasiCompact (P.V.hom ≫ s))

local instance : IsSeparated (packageSupport s P).hom :=
  haveI : IsSeparated s := ‹IsSeparated (Over.mk s).hom›
  inferInstanceAs (IsSeparated (P.V.hom ≫ s))

set_option backward.isDefEq.respectTransparency true in
set_option backward.isDefEq.respectTransparency.types true in
/-- The open restriction of the packaged correspondence is `restrictedTwist`
with the realization's two coefficient maps. -/
theorem package_restrictSupport_eq_restrictedTwist {M : Realized ℓ X}
    [Fintype Γ] (hP : IsFiniteGeometricTorsor X P)
    {d : P.V.left ⟶ X} (hd : d ≫ s = P.V.hom ≫ s)
    {F : X ⟶ X} (hF : F ≫ s = s)
    (φ : (U[packageFrobenius s F hF]).obj M ⟶ M)
    (v : (U[packageUntwistedSecondLeg s P d hd]).obj M ⟶
      (U[packageFirstLeg s P]).obj M)
    (W : P.V.left.Opens) :
    let c := packageCorrespondenceOfPullbackMaps (ℓ := ℓ) (𝒦 := M) s P hP hd hF φ v
    let r := c.restrictSupport W
    let j : r.C ⟶ packageSupport s P := c.supportOpenInclusion W
    let f := packageFirstLeg s P
    letI : IsFinite f.left := hP.2.1
    letI : Etale f.left := P.V.prop
    letI : Surjective f.left := ⟨hP.2.2.1⟩
    r = restrictedTwist (ℓ := ℓ) (X := SeparatedFiniteType.of (Over.mk s))
      (Y := SeparatedFiniteType.of (packageSupport s P)) (Z := SeparatedFiniteType.of r.C)
      f (packageUntwistedSecondLeg s P d hd) (packageFrobenius s F hF)
      j (hOpen := inferInstanceAs (IsOpenImmersion W.ι)) φ v
      ((torsorUpperStarToUpperShriek ℓ f (deck_inv_comp P) (deck_inv_comp_deck_inv P)
        (isGaloisAction_deck_inv P hP)).app M) := rfl

end Package

end Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz

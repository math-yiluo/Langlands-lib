import Langlands.Shimura.PEL.HarrisKottwitzTraitVirtualTupleRecovery

/-! # Recovering geometric fixed points by representability at tame level -/

open CategoryTheory AlgebraicGeometry Opposite NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Cohomology.EtaleSmoothProperInertia Langlands.GaloisRepresentation
open Langlands.Geometry.EtaleFrobeniusCorrespondenceLefschetz
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL Langlands.Shimura.PEL.KottwitzPointCount
open Langlands.Shimura.PEL.HarrisKottwitz Langlands.Shimura.PEL.HarrisTaylorCMWeilLevel

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1200000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

namespace IntegralRepresentation

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L] [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}}
    {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {U W : TameLevel D p}

section Representability

variable {S : PrimeLocalBases K p}

private theorem exists_represented_hom
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (Y : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W) :
    ∃ y : S ⟶ RW.scheme, ∀ c : _root_.ConnectedComponents S.obj.left,
      let k := S.componentInclusion c
      Quotient.mk _ (Y.pullbackOver k.hom.left (Over.w k.hom)) =
        RW.represents.hom.app (op S) (ULift.up y) c := by
  let q : (integralLevelFunctor Dat P hAway compatibility W).obj (op S) := fun c =>
    let k := S.componentInclusion c
    Quotient.mk _ (Y.pullbackOver k.hom.left (Over.w k.hom))
  refine ⟨(RW.represents.inv.app (op S) q).down, fun c => ?_⟩
  exact congrFun (Iso.inv_hom_id_apply (RW.represents.app (op S)) q).symm c

variable [ConnectedSpace S.obj.left]

private theorem leg_equality_of_iso
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U) (φ : S ⟶ S) (hU : TameLevelSufficientlySmall D p U)
    (Y : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W)
    (e : WithAwayLevel.Iso ((Y.translate b).pullbackOver φ.hom.left (Over.w φ.hom))
      (Y.translate a)) (y : S ⟶ RW.scheme)
    (c : _root_.ConnectedComponents S.obj.left)
    (hy : let k := S.componentInclusion c
          Quotient.mk _ (Y.pullbackOver k.hom.left (Over.w k.hom)) =
            RW.represents.hom.app (op S) (ULift.up y) c) :
    y ≫ RW.levelMap a RU = φ ≫ y ≫ RW.levelMap b RU := by
  let k := S.componentInclusion c
  let φc := PrimeLocalBases.componentHomTo φ c c (Subsingleton.elim _ _)
  have hcomm : φc ≫ k = k ≫ φ := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Langlands.AlgebraicGeometry.componentHomTo_ι φ.hom.left c c (Subsingleton.elim _ _)
  let x := Y.pullbackOver k.hom.left (Over.w k.hom)
  apply (RW.levelMap_eq_precomp_iff_existsUnique_iso RU a b φ y c x hU hy).mpr
  have ei : WithAwayLevel.Iso
      ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) (x.translate a) := by
    dsimp only [x]
    rw [← Y.pullbackOver_translate b k.hom.left (Over.w k.hom),
      ← Y.pullbackOver_translate a k.hom.left (Over.w k.hom)]
    refine ((Y.translate b).pullbackCompIso k.hom.left φc.hom.left
      (Over.w k.hom) (Over.w φc.hom)).symm.trans
      (WithAwayLevel.Iso.trans ?_ (e.pullbackOver k.hom.left (Over.w k.hom)))
    change WithAwayLevel.Iso
      ((Y.translate b).pullbackOver (φc ≫ k).hom.left (Over.w (φc ≫ k).hom)) _
    rw [hcomm]
    exact (Y.translate b).pullbackCompIso φ.hom.left k.hom.left
      (Over.w φ.hom) (Over.w k.hom)
  exact ⟨ei, trivial, fun i _ => i.eq_of_small hU ei⟩

private theorem iso_of_represents
    {RW : IntegralRepresentation Dat P hAway compatibility W}
    {a b : W ⟶ U} {φ : S ⟶ S} {y : S ⟶ RW.scheme}
    (t : FixedTuple RW a b φ y)
    (Y : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W)
    (c : _root_.ConnectedComponents S.obj.left)
    (hy : let k := S.componentInclusion c
          Quotient.mk _ (Y.pullbackOver k.hom.left (Over.w k.hom)) =
            RW.represents.hom.app (op S) (ULift.up y) c) :
    Nonempty (WithAwayLevel.Iso t.representative Y) := by
  let k := S.componentInclusion c
  let i : S.component c ≅ S := ObjectProperty.isoMk _ (Over.isoMk
    (Langlands.AlgebraicGeometry.componentInclusionIso S.obj.left c) (by
      rw [Langlands.AlgebraicGeometry.componentInclusionIso_hom]
      rfl))
  have hi : i.hom = k := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Langlands.AlgebraicGeometry.componentInclusionIso_hom S.obj.left c
  have hret : i.inv ≫ k = 𝟙 S := hi ▸ i.inv_hom_id
  let pull := WithAwayLevel.connectedClassTowerPullback Dat P hAway compatibility
    (X := S.component c) (Y := S) i.inv
  have he := congrArg (pull.app W) ((t.represents c).trans hy.symm)
  let restrict := WithAwayLevel.connectedClassTowerPullback Dat P hAway compatibility k
  change (restrict ≫ pull).app W (Quotient.mk _ t.representative) =
    (restrict ≫ pull).app W (Quotient.mk _ Y) at he
  dsimp only [restrict, pull] at he
  rw [WithAwayLevel.connectedClassTowerPullback_comp, hret,
    WithAwayLevel.connectedClassTowerPullback_id] at he
  exact Quotient.exact he

end Representability

variable (v : FinitePlacesAbove K (rationalPrimePlace p))
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U) (m : ℕ) (hU : TameLevelSufficientlySmall D p U)

local notation "geo" f:max => geometricLevelMap v (traitLevelMap v (RW.levelMap f RU))
local notation "Z" => fixedPoints
  (placeGeometricSpecialToResidueClosure (Subtype.val v) (Over.hom (traitModel v RU.scheme)))
  (geo a) (geo b)
  (placeGeometricSpecialFrobenius (Subtype.val v) (Over.hom (traitModel v RU.scheme)) m)
local notation "φ" => traitGeometricFrobenius v m
local notation "t" => traitVirtualTuple v RW RU a b m hU

/-- Every translated isomorphism on the geometric base is realized by a fixed
point with an intertwining isomorphism of the representatives at level `W`. -/
theorem exists_traitVirtualTuple_iso
    (Y : WithAwayLevel (Dat := Dat) (P := P) (s := (traitGeometricBase v).obj.hom)
      hAway compatibility W)
    (e : WithAwayLevel.Iso ((Y.translate b).pullbackOver (φ).hom.left (Over.w (φ).hom))
      (Y.translate a)) :
    ∃ (z : Z) (i : WithAwayLevel.Iso (t z).representative Y),
      (t z).virtualIso.trans (i.translate a) =
        ((i.translate b).pullbackOver (φ).hom.left (Over.w (φ).hom)).trans e := by
  let S := traitGeometricBase v
  let c : _root_.ConnectedComponents S.obj.left := Classical.choice inferInstance
  obtain ⟨y, hy⟩ := exists_represented_hom (S := S) RW Y
  have hleg := leg_equality_of_iso RW RU a b φ hU Y e y c (hy c)
  let F := traitFixedPointHomEquiv v (RW.levelMap a RU) (RW.levelMap b RU) m
  let z := F.symm ⟨y, hleg⟩
  have hz : (F z).1 = y := congrArg Subtype.val (F.apply_symm_apply ⟨y, hleg⟩)
  have hy' := hy c
  rw [← hz] at hy'
  obtain ⟨i⟩ := iso_of_represents (t z) Y c hy'
  exact ⟨z, i, WithAwayLevel.Iso.eq_of_small hU _ _⟩

/-- An isomorphism of the source-level representatives determines equality
of the geometric fixed points without a condition on their virtual isomorphisms. -/
theorem eq_of_traitVirtualTuple_iso (z z' : Z)
    (i : WithAwayLevel.Iso (t z).representative (t z').representative) : z = z' := by
  let S := traitGeometricBase v
  let F := traitFixedPointHomEquiv v (RW.levelMap a RU) (RW.levelMap b RU) m
  apply F.injective
  apply Subtype.ext
  apply ULift.up_injective
  apply (RW.represents.app (op S)).toEquiv.injective
  change RW.represents.hom.app (op S) (ULift.up (F z).1) =
    RW.represents.hom.app (op S) (ULift.up (F z').1)
  funext c
  refine ((t z).represents c).symm.trans (Eq.trans ?_ ((t z').represents c))
  let k := S.componentInclusion c
  exact Quotient.sound ⟨i.pullbackOver k.hom.left (Over.w k.hom)⟩

/-- Recovery and uniqueness of the fixed point from a translated tuple. -/
theorem traitVirtualTupleRecovery : TraitVirtualTupleRecoveryStatement v RW RU a b m hU :=
  ⟨exists_traitVirtualTuple_iso v RW RU a b m hU, eq_of_traitVirtualTuple_iso v RW RU a b m hU⟩

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

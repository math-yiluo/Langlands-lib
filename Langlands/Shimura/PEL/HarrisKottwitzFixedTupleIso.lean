import Langlands.Shimura.PEL.HarrisKottwitzTameIsoUniqueness

/-! # Isomorphisms of tuples at a fixed point of a Harris correspondence -/

noncomputable section

open CategoryTheory AlgebraicGeometry Opposite

set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel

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
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p} {P : Prerequisites.{0}}
    {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S : PrimeLocalBases K p} {U W : TameLevel D p}

local notation "F" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility

namespace IntegralRepresentation

private theorem represents_levelMap
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (f : W ⟶ U) (y : S ⟶ RW.scheme) :
    RU.represents.hom.app (op S) (ULift.up (y ≫ RW.levelMap f RU)) =
      ((F).obj (op S)).map f (RW.represents.hom.app (op S) (ULift.up y)) := by
  let y' : (uliftYoneda.{1}.obj RW.scheme).obj (op S) := ULift.up y
  have hmap := congrArg (fun η : uliftYoneda.{1}.obj RW.scheme ⟶ uliftYoneda.{1}.obj RU.scheme =>
    η.app (op S) y') (RW.uliftYoneda_map_levelMap f RU)
  change ULift.up (y ≫ RW.levelMap f RU) = RU.represents.inv.app (op S)
    (((F).obj (op S)).map f (RW.represents.hom.app (op S) (ULift.up y))) at hmap
  rw [hmap]
  exact Iso.inv_hom_id_apply (RU.represents.app (op S)) _

/-- At a sufficiently small target level, equality of the two legs is equivalent to
a unique isomorphism of the translated tuples with pullback on the second leg. -/
def FixedTupleIsoStatement [ConnectedSpace S.obj.left]
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U)
    (φ : S ⟶ S) (y : S ⟶ RW.scheme) (c : _root_.ConnectedComponents S.obj.left)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := (PrimeLocalBases.component S c).obj.hom)
      hAway compatibility W) : Prop :=
  TameLevelSufficientlySmall D p U →
  Quotient.mk _ x = RW.represents.hom.app (op S) (ULift.up y) c →
  let φc := PrimeLocalBases.componentHomTo φ c c (Subsingleton.elim _ _)
  y ≫ RW.levelMap a RU = φ ≫ y ≫ RW.levelMap b RU ↔
    ∃! _e : WithAwayLevel.Iso
      ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) (x.translate a), True

/-- The representing isomorphisms identify equality of the legs with equality of
quotient classes, and smallness of the target level gives uniqueness. -/
theorem levelMap_eq_precomp_iff_existsUnique_iso [ConnectedSpace S.obj.left]
    (RW : IntegralRepresentation Dat P hAway compatibility W)
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (a b : W ⟶ U)
    (φ : S ⟶ S) (y : S ⟶ RW.scheme) (c : _root_.ConnectedComponents S.obj.left)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := (PrimeLocalBases.component S c).obj.hom)
      hAway compatibility W) : FixedTupleIsoStatement RW RU a b φ y c x := by
  intro hU hx
  let v := RW.represents.hom.app (op S) (ULift.up y)
  have hx' : Quotient.mk _ x = v c := hx
  let e : Langlands.AlgebraicGeometry.componentMap φ.hom.left c = c :=
    Subsingleton.elim _ _
  let φc := PrimeLocalBases.componentHomTo φ c c e
  let u := y ≫ RW.levelMap b RU
  have hb : RU.represents.hom.app (op S) (ULift.up (φ ≫ u)) =
      ((F).map φ.op).app U (((F).obj (op S)).map b v) := by
    have hn := RU.represents.hom.naturality_apply φ.op
      (ULift.up u : (uliftYoneda.{1}.obj RU.scheme).obj (op S))
    change RU.represents.hom.app (op S) (ULift.up (φ ≫ u)) =
      ((F).map φ.op).app U (RU.represents.hom.app (op S) (ULift.up u)) at hn
    rw [represents_levelMap] at hn
    exact hn
  have hclasses :
      y ≫ RW.levelMap a RU = φ ≫ u ↔
        ((F).obj (op S)).map a v = ((F).map φ.op).app U (((F).obj (op S)).map b v) := by
    constructor
    · intro hy
      have hh := congrArg (fun z : S ⟶ RU.scheme =>
        RU.represents.hom.app (op S) (ULift.up z)) hy
      rwa [represents_levelMap, hb] at hh
    · intro hv
      apply ULift.up_injective
      apply (RU.represents.app (op S)).toEquiv.injective
      change RU.represents.hom.app (op S) (ULift.up (y ≫ RW.levelMap a RU)) =
        RU.represents.hom.app (op S) (ULift.up (φ ≫ u))
      rw [represents_levelMap, hb]
      exact hv
  have htranslate (f : W ⟶ U) :
      ((F).obj (op S)).map f v c = Quotient.mk _ (x.translate f) := by
    change (WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
      (s := (PrimeLocalBases.component S c).obj.hom) (hAway := hAway)
      (compatibility := compatibility)).map f (v c) = _
    rw [← hx']
    rfl
  have hpull : ((F).map φ.op).app U (((F).obj (op S)).map b v) c =
      Quotient.mk _ ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) := by
    change (WithAwayLevel.classTowerPullback Dat P hAway compatibility φ).app U
      (((F).obj (op S)).map b v) c = _
    rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility φ U _ c c e,
      htranslate]
    rfl
  change y ≫ RW.levelMap a RU = φ ≫ u ↔
    ∃! _e : WithAwayLevel.Iso
      ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) (x.translate a), True
  rw [hclasses]
  constructor
  · intro hy
    have hc := congrFun hy c
    rw [htranslate, hpull] at hc
    obtain ⟨i⟩ : Nonempty (WithAwayLevel.Iso
        ((x.translate b).pullbackOver φc.hom.left (Over.w φc.hom)) (x.translate a)) :=
      Quotient.exact hc.symm
    exact ⟨i, trivial, fun i' _ => i'.eq_of_small hU i⟩
  · rintro ⟨i, -, -⟩
    funext d
    rw [Subsingleton.elim d c, htranslate, hpull]
    symm
    apply Quotient.sound
    exact ⟨i⟩

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

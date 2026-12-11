import Langlands.Shimura.PEL.HarrisKottwitzIntegralRepresentability

/-! # Integral moduli points attached to actual tuples -/

noncomputable section

open AlgebraicGeometry CategoryTheory Opposite NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.Global Langlands.Global.AdelicFunctoriality
open Langlands.Shimura.PEL

set_option autoImplicit false
set_option hygiene false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 900000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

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
    {P : Prerequisites.{0}} {h : RationalProfiniteIntegerAdeleComparison}
    {hAway : PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}
    {S T : PrimeLocalBases K p} {U W : TameLevel D p}

local notation "F" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Tuple" S:max U:max => WithAwayLevel (Dat := Dat) (P := P)
  (s := (S : PrimeLocalBases K p).obj.hom) hAway compatibility U

namespace WithAwayLevel

/-- Take the class of the restriction of the tuple to each open connected component. -/
def componentClasses (x : Tuple S U) : ((F).obj (op S)).obj U :=
  fun c => Quotient.mk _ (x.pullbackOver (S.componentInclusion c).hom.left
    (Over.w (S.componentInclusion c).hom))

theorem componentClasses_translate (x : Tuple S U) (k : U ⟶ W) :
    ((F).obj (op S)).map k (x.componentClasses (S := S)) =
      (x.translate k).componentClasses (S := S) := by
  funext c
  change Quotient.mk _ ((x.pullbackOver (S.componentInclusion c).hom.left
    (Over.w (S.componentInclusion c).hom)).translate k) =
      Quotient.mk _ ((x.translate k).pullbackOver (S.componentInclusion c).hom.left
        (Over.w (S.componentInclusion c).hom))
  rw [pullbackOver_translate]

theorem componentClasses_pullback (x : Tuple S U) (f : T ⟶ S) :
    ((F).map f.op).app U (x.componentClasses (S := S)) =
      (x.pullbackOver f.hom.left (Over.w f.hom)).componentClasses (S := T) := by
  funext c
  let d := Langlands.AlgebraicGeometry.componentMap f.hom.left c
  let k := PrimeLocalBases.componentHomTo f c d rfl
  let i := S.componentInclusion d
  let i' := T.componentInclusion c
  change (classTowerPullback Dat P hAway compatibility f).app U
    (x.componentClasses (S := S)) c = _
  rw [classTowerPullback_app_eq Dat P hAway compatibility f U _ c d rfl]
  change Quotient.mk _ ((x.pullbackOver i.hom.left (Over.w i.hom)).pullbackOver
    k.hom.left (Over.w k.hom)) = Quotient.mk _
      ((x.pullbackOver f.hom.left (Over.w f.hom)).pullbackOver i'.hom.left (Over.w i'.hom))
  have hki : k ≫ i = i' ≫ f := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    exact Langlands.AlgebraicGeometry.componentHomTo_ι f.hom.left c d rfl
  apply Quotient.sound
  refine ⟨(x.pullbackCompIso i.hom.left k.hom.left (Over.w i.hom) (Over.w k.hom)).symm.trans ?_⟩
  change Iso (x.pullbackOver (k ≫ i).hom.left (Over.w (k ≫ i).hom)) _
  rw [hki]
  exact x.pullbackCompIso f.hom.left i'.hom.left (Over.w f.hom) (Over.w i'.hom)

end WithAwayLevel

namespace IntegralRepresentation

/-- The point of the representing scheme given by the isomorphism classes of an actual tuple. -/
def tuplePoint (R : IntegralRepresentation Dat P hAway compatibility U)
    (x : Tuple S U) : S ⟶ R.scheme :=
  (R.represents.inv.app (op S) (x.componentClasses (S := S))).down

@[simp]
theorem represents_tuplePoint (R : IntegralRepresentation Dat P hAway compatibility U)
    (x : Tuple S U) :
    R.represents.hom.app (op S) (ULift.up (R.tuplePoint x)) = x.componentClasses (S := S) :=
  Iso.inv_hom_id_apply (R.represents.app (op S)) _

theorem tuplePoint_of_represents (R : IntegralRepresentation Dat P hAway compatibility U)
    (x : Tuple S U) (y : S ⟶ R.scheme)
    (hy : x.componentClasses (S := S) = R.represents.hom.app (op S) (ULift.up y)) :
    R.tuplePoint x = y := by
  apply ULift.up_injective
  apply (R.represents.app (op S)).toEquiv.injective
  change R.represents.hom.app (op S) (ULift.up (R.tuplePoint x)) =
    R.represents.hom.app (op S) (ULift.up y)
  rwa [R.represents_tuplePoint x]

theorem tuplePoint_congr (R : IntegralRepresentation Dat P hAway compatibility U)
    {x x' : Tuple S U} (e : WithAwayLevel.Iso x x') :
    R.tuplePoint x = R.tuplePoint x' := by
  apply R.tuplePoint_of_represents
  rw [R.represents_tuplePoint x']
  funext c
  exact Quotient.sound ⟨e.pullbackOver (S.componentInclusion c).hom.left
    (Over.w (S.componentInclusion c).hom)⟩

@[reassoc]
theorem tuplePoint_translate (R : IntegralRepresentation Dat P hAway compatibility U)
    (R' : IntegralRepresentation Dat P hAway compatibility W) (x : Tuple S U)
    (k : U ⟶ W) :
    R.tuplePoint x ≫ R.levelMap k R' = R'.tuplePoint (x.translate k) := by
  let y : (uliftYoneda.{1}.obj R.scheme).obj (op S) := ULift.up (R.tuplePoint x)
  have hk := congrArg (fun η : uliftYoneda.{1}.obj R.scheme ⟶ uliftYoneda.{1}.obj R'.scheme =>
    η.app (op S) y) (R.uliftYoneda_map_levelMap k R')
  change ULift.up (R.tuplePoint x ≫ R.levelMap k R') = R'.represents.inv.app (op S)
    (((F).obj (op S)).map k (R.represents.hom.app (op S) (ULift.up (R.tuplePoint x)))) at hk
  rw [R.represents_tuplePoint x, x.componentClasses_translate k] at hk
  exact congrArg ULift.down hk

theorem tuplePoint_precomp (R : IntegralRepresentation Dat P hAway compatibility U)
    (f : T ⟶ S) (x : Tuple S U) :
    f ≫ R.tuplePoint x = R.tuplePoint (x.pullbackOver f.hom.left (Over.w f.hom)) := by
  have hf := R.represents.hom.naturality_apply f.op
    (ULift.up (R.tuplePoint x) : (uliftYoneda.{1}.obj R.scheme).obj (op S))
  change R.represents.hom.app (op T) (ULift.up (f ≫ R.tuplePoint x)) =
    ((F).map f.op).app U (R.represents.hom.app (op S) (ULift.up (R.tuplePoint x))) at hf
  rw [R.represents_tuplePoint x, x.componentClasses_pullback f] at hf
  exact (R.tuplePoint_of_represents _ _ hf.symm).symm

end IntegralRepresentation

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

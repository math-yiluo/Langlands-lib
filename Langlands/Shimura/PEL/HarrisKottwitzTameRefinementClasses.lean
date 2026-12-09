import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementCover
import Langlands.Shimura.PEL.HarrisKottwitzTameSmallRigidity

/-! # Tame refinement classes on connected test schemes -/

noncomputable section

open CategoryTheory AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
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
    {U W : TameLevel D p} {S T : PrimeLocalBases K p} [ConnectedSpace T.obj.left]
    {f : U ⟶ W} {x : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W}

namespace TameRefinementCover

variable (R : TameRefinementCover x.level f) (b : T ⟶ S)

local notation "classes" => WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
  (s := T.obj.hom) (hAway := hAway) (compatibility := compatibility)

/-- Over a connected test scheme, the lifts to the fixed-tuple cover are
exactly the fine-level classes over the class of the pulled-back coarse tuple. -/
def connectedTestClassEquiv (hW : TameLevelSufficientlySmall D p W) :
    (Over.mk b.hom.left ⟶ R.cover.obj) ≃
      {u : (classes).obj U // (classes).map f u =
        Quotient.mk _ (x.pullbackOver b.hom.left (Over.w b.hom))} :=
  Equiv.ofBijective
    (fun k => ⟨Quotient.mk _ (R.homTuple b.hom.left (Over.w b.hom) k),
      congrArg (Quotient.mk _) (R.homTuple_translate b.hom.left (Over.w b.hom) k)⟩) (by
    constructor
    · intro k l he
      obtain ⟨e⟩ := Quotient.exact (congrArg Subtype.val he)
      let eCoarse : WithAwayLevel.Iso (x.pullbackOver b.hom.left (Over.w b.hom))
          (x.pullbackOver b.hom.left (Over.w b.hom)) :=
        { tupleIso := e.tupleIso
          orbit_eq a := by
            have ha := (e.translate f).orbit_eq a
            change TameOrbit.postcomp (e.tupleIso.awayMap a)
                (((R.homRefinement b.hom.left (Over.w b.hom) k).val.translate f).orbit a) =
              ((R.homRefinement b.hom.left (Over.w b.hom) l).val.translate f).orbit a at ha
            rw [(R.homRefinement _ _ k).property, (R.homRefinement _ _ l).property] at ha
            exact ha }
      apply (R.testHomEquiv b.hom.left (Over.w b.hom)).injective
      apply Subtype.ext
      apply AwayLevel.ext_orbit
      intro a
      have hid : e.tupleIso.awayMap a = LinearMap.id :=
        eCoarse.awayMap_eq_id_of_small hW a
      have hfun : (⇑(e.tupleIso.awayMap a)) = id := by
        funext z
        exact DFunLike.congr_fun hid z
      have ha := e.orbit_eq a
      change TameOrbit.postcomp (e.tupleIso.awayMap a)
          ((R.homRefinement b.hom.left (Over.w b.hom) k).val.orbit a) =
        (R.homRefinement b.hom.left (Over.w b.hom) l).val.orbit a at ha
      rw [hfun, TameOrbit.postcomp_id] at ha
      exact ha
    · rintro ⟨u, hu⟩
      obtain ⟨y, rfl⟩ := Quotient.exists_rep u
      have hcoarse : Quotient.mk _ (y.translate f) =
          Quotient.mk _ (x.pullbackOver b.hom.left (Over.w b.hom)) := hu
      obtain ⟨e⟩ := Quotient.exact hcoarse
      let E := R.testHomEquiv b.hom.left (Over.w b.hom)
      let k := E.symm e.moveRefinement
      have hk : (R.homRefinement b.hom.left (Over.w b.hom) k).val =
          e.moveRefinement.val := congrArg Subtype.val (E.apply_symm_apply _)
      refine ⟨k, Subtype.ext ?_⟩
      change Quotient.mk _ (WithAwayLevel.mk _ (R.homRefinement _ _ k).val) = Quotient.mk _ y
      rw [hk]
      exact Quotient.sound ⟨e.moveRefinementIso.symm⟩)

end TameRefinementCover

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

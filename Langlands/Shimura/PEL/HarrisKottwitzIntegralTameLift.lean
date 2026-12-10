import Langlands.Shimura.PEL.HarrisKottwitzTameRelativeRepresentability
import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelMapSurjective

/-! # Finite étale local tame refinements of integral Harris classes -/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open PrimeLocalBases (component componentInclusion componentHomTo)
open Langlands.AlgebraicGeometry (componentι componentMap componentMap_comp componentHomTo_unique)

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
    {U W : TameLevel D p} {S : PrimeLocalBases K p}

local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Class" T:arg V:arg =>
  Functor.obj (integralLevelFunctor Dat P hAway compatibility V) (op T)

/-- A finite étale surjective test morphism carrying a fine class above a given coarse class. -/
structure IntegralTameLift (f : U ⟶ W) (v : Class S W) where
  test : PrimeLocalBases K p
  π : test ⟶ S
  cls : Class test U
  finite : IsFinite π.hom.left
  etale : Etale π.hom.left
  surjective : Surjective π.hom.left
  forget_cls : ((tower).obj (op test)).map f cls = ((tower).map π.op).app W v

attribute [instance] IntegralTameLift.finite IntegralTameLift.etale IntegralTameLift.surjective

private theorem exists_lift_at_point (f : U ⟶ W) (v : Class S W) (s : S.obj.left) :
    ∃ (T : PrimeLocalBases K p) (b : T ⟶ S) (u : Class T U),
      ((tower).obj (op T)).map f u = ((tower).map b.op).app W v ∧
        s ∈ Set.range b.hom.left := by
  let d := _root_.ConnectedComponents.mk s
  obtain ⟨x, hx⟩ := Quotient.exists_rep (v d)
  let R := TameRefinementCover.ofLevel x.level f
  let z := R.cover.obj.hom
  let T : PrimeLocalBases K p :=
    ⟨Over.mk (z ≫ (component S d).obj.hom), LocallyOfFiniteType.isLocallyNoetherian z⟩
  let : IsLocallyNoetherian T.obj.left := T.property
  let a : T ⟶ component S d := ObjectProperty.homMk (Over.homMk z rfl)
  let i := componentInclusion S d
  let b := a ≫ i
  let k : Over.mk a.hom.left ⟶ R.cover.obj := Over.homMk (𝟙 _) (Category.id_comp _)
  let u : Class T U := fun e =>
    let c := componentInclusion T e
    Quotient.mk _ (R.homTuple (c ≫ a).hom.left (Over.w (c ≫ a).hom)
      (R.compLift a.hom.left c.hom.left k))
  refine ⟨T, b, u, ?_, ?_⟩
  · funext e
    let c := componentInclusion T e
    have hb : componentMap b.hom.left e = d := by
      change componentMap (a.hom.left ≫ i.hom.left) e = d
      rw [componentMap_comp]
      exact PrimeLocalBases.componentMap_componentInclusion S d _
    have he : componentHomTo b e d hb = c ≫ a := by
      apply ObjectProperty.hom_ext
      apply Over.OverMorphism.ext
      symm
      apply componentHomTo_unique b.hom.left e d hb
      exact Category.assoc _ _ _
    change ((tower).obj (op T)).map f u e =
      (WithAwayLevel.classTowerPullback Dat P hAway compatibility b).app W v e
    rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility b W v e d hb, he, ← hx]
    exact congrArg (Quotient.mk _) (R.homTuple_translate _ _ _)
  · let t : (component S d).obj.left := ⟨s, rfl⟩
    obtain ⟨y, hy⟩ := R.surjective_cover.1 t
    refine ⟨y, ?_⟩
    change i.hom.left (z y) = s
    rw [hy]
    rfl

/-- A relative representative of the tame level map over a coarse class is a finite
étale surjection, and its universal fine class lifts the given class. -/
def integralTameLift (f : U ⟶ W) (hW : TameLevelSufficientlySmall D p W) (v : Class S W) :
    IntegralTameLift f v := by
  let r := integralLevelMapRelativelyFiniteEtale (Dat := Dat) (P := P)
    (hAway := hAway) (compatibility := compatibility) f hW
  let g := uliftYonedaEquiv.{1}.symm v
  let Z := r.rep.pullback g
  let a := r.rep.fst g
  let π := r.rep.snd g
  let hpb := r.rep.isPullback g
  refine ⟨Z, π, uliftYonedaEquiv.{1} a, (r.property_snd g).1, (r.property_snd g).2,
    ⟨fun s => ?_⟩, ?_⟩
  · obtain ⟨T, b, u, hu, y, hy⟩ := exists_lift_at_point f v s
    have hw : uliftYonedaEquiv.{1}.symm u ≫ (tower).flip.map f = uliftYoneda.{1}.map b ≫ g := by
      apply uliftYonedaEquiv.{1}.injective
      rw [uliftYonedaEquiv_comp, Equiv.apply_symm_apply]
      change ((tower).obj (op T)).map f u = uliftYonedaEquiv.{1} (uliftYoneda.{1}.map b ≫ g)
      have hb := congrArg (uliftYonedaEquiv.{1} (X := T)) (uliftYonedaEquiv_symm_map b.op v)
      simp only [Equiv.apply_symm_apply] at hb
      exact hu.trans hb
    let k := hpb.lift (uliftYonedaEquiv.{1}.symm u) (uliftYoneda.{1}.map b) hw
    let l := (ULiftYoneda.fullyFaithful.{1} (PrimeLocalBases K p)).preimage k
    have hl : l ≫ π = b := by
      apply uliftYoneda.{1}.map_injective
      rw [Functor.map_comp, Functor.FullyFaithful.map_preimage]
      exact hpb.lift_snd _ _ _
    refine ⟨l.hom.left y, ?_⟩
    rw [← Scheme.Hom.comp_apply]
    exact (congrArg (fun m => m.hom.left y) hl).trans hy
  · have eq := congrArg (uliftYonedaEquiv.{1} (X := Z)) hpb.w
    rw [uliftYonedaEquiv_comp] at eq
    change ((tower).obj (op Z)).map f (uliftYonedaEquiv.{1} a) = _ at eq
    have hπ := congrArg (uliftYonedaEquiv.{1} (X := Z)) (uliftYonedaEquiv_symm_map π.op v)
    exact eq.trans (hπ.symm.trans (Equiv.apply_symm_apply _ _))

#print axioms exists_lift_at_point
#print axioms integralTameLift

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

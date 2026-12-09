import Langlands.Shimura.PEL.HarrisKottwitzIntegralLevelMapFiniteEtaleProof

/-! # Surjective level maps of integral Harris moduli schemes

Every orbit at a coarse tame level is the image of an orbit at a finer level, so the
finite étale cover of refinements of a coarse level structure has nonempty geometric
fibres and is surjective. The cover factors through the level map of representing
schemes over each connected component, so every level map of integral Harris moduli
schemes is surjective. With `integralLevelMapFiniteEtale` this recovers that the level
maps of Kottwitz, J. Amer. Math. Soc. 5 (1992), §6, printed p. 392, are finite étale
surjections.
-/

noncomputable section

open CategoryTheory CategoryTheory.Limits Opposite AlgebraicGeometry

set_option autoImplicit false
set_option maxHeartbeats 1500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace Langlands.Shimura.PEL.RightOrbit

variable {G : Type*} {X : Type*} [Group G] [MulAction Gᵐᵒᵖ X] {U V : Subgroup G}

/-- Right translation of orbits is surjective. -/
theorem translate_surjective (g : G) (hg : ∀ u ∈ U, g⁻¹ * u * g ∈ V) :
    Function.Surjective (translate (X := X) (U := U) (V := V) g hg) := by
  intro q
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  refine ⟨mk U (right x g⁻¹), ?_⟩
  rw [translate_mk, right_mul, inv_mul_cancel, right_one]
  rfl

end Langlands.Shimura.PEL.RightOrbit

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open NumberField Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry.FiniteEtale Langlands.Shimura.PEL
open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)
open PrimeLocalBases (component componentInclusion componentHomTo)
open Langlands.AlgebraicGeometry
  (componentDesc componentι componentι_componentDesc component_hom_ext componentMap
    componentMap_comp componentHomTo_ι componentHomTo_unique componentOpenCover)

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
    {U W : TameLevel D p}

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact (Nat.Prime p)] in
/-- Translation of orbits along an arrow of tame levels is surjective. -/
theorem TameOrbit.translate_surjective {M : Type} (f : U ⟶ W) :
    Function.Surjective (TameOrbit.translate (M := M) f) := by
  let := precomposition (D := D) (p := p) M
  exact RightOrbit.translate_surjective f.element f.respects

section Fibre

variable {S : Scheme.{0}} [IsLocallyNoetherian S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
    {X : HarrisKottwitzPrimeLocalTuple Dat P s}

/-- Every coarse orbit at a geometric point has a refinement. -/
instance TameRefinementFibre.nonempty (η : X.AwayLevel hAway compatibility W) (f : U ⟶ W)
    (a : HarrisGeometricPoint S) : Nonempty (TameRefinementFibre η f a) := by
  obtain ⟨q, hq⟩ := TameOrbit.translate_surjective f (η.orbit a)
  exact ⟨⟨q, hq⟩⟩

/-- The finite étale cover of refinements of a coarse level structure is surjective. -/
theorem TameRefinementCover.surjective_cover {η : X.AwayLevel hAway compatibility W}
    {f : U ⟶ W} (R : TameRefinementCover η f) : Surjective R.cover.obj.hom := by
  constructor
  intro t
  let a := HarrisGeometricPoint.ofResidue S t
  let φ : Fiber a.hom R.cover := (R.fibreEquiv a).symm (Classical.arbitrary _)
  obtain ⟨y⟩ : Nonempty (Spec (CommRingCat.of a.Ω)) := inferInstance
  refine ⟨φ.left y, ?_⟩
  rw [← Scheme.Hom.comp_apply, Over.w φ]
  change (S.fromSpecResidueField t)
    ((Spec.map (CommRingCat.ofHom (algebraMap (S.residueField t)
      (AlgebraicClosure (S.residueField t))))) y) = t
  exact Scheme.fromSpecResidueField_apply t _

end Fibre

section LevelMap

variable {S Y : PrimeLocalBases K p} {f : U ⟶ W}
    {x : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W}

local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility
local notation "Class" B:arg V:arg =>
  Functor.obj (integralLevelFunctor Dat P hAway compatibility V) (op B)

variable (R : TameRefinementCover x.level f)

private def liftTuple (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) :
    WithAwayLevel (Dat := Dat) (P := P) (s := Y.obj.hom) hAway compatibility U :=
  R.homTuple b.hom.left (Over.w b.hom) k

private def liftClass (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) : Class Y U :=
  fun c => Quotient.mk _ (liftTuple R (componentInclusion Y c ≫ b)
    (R.compLift b.hom.left (componentInclusion Y c).hom.left k))

private def coarseClass (b : Y ⟶ S)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := S.obj.hom) hAway compatibility W) :
    Class Y W :=
  fun c => Quotient.mk _ (x.pullbackOver ((componentInclusion Y c ≫ b).hom.left)
    (Over.w (componentInclusion Y c ≫ b).hom))

private theorem liftClass_translate (b : Y ⟶ S) (k : Over.mk b.hom.left ⟶ R.cover.obj) :
    ((tower).obj (op Y)).map f (liftClass R b k) = coarseClass b x := by
  funext c
  change Quotient.mk _ ((liftTuple R _ _).translate f) =
    Quotient.mk _ (x.pullbackOver ((componentInclusion Y c ≫ b).hom.left)
      (Over.w (componentInclusion Y c ≫ b).hom))
  exact congrArg (Quotient.mk _) (R.homTuple_translate _ _ _)

private theorem represents_component (RW : IntegralRepresentation Dat P hAway compatibility W)
    (c : _root_.ConnectedComponents RW.scheme.obj.left) (b : Y ⟶ component RW.scheme c)
    (x : WithAwayLevel (Dat := Dat) (P := P) (s := (component RW.scheme c).obj.hom)
      hAway compatibility W) (hx : Quotient.mk _ x = RW.universalClass c) :
    RW.represents.hom.app (op Y) (ULift.up (b ≫ componentInclusion RW.scheme c)) =
      coarseClass b x := by
  let g := b ≫ componentInclusion RW.scheme c
  rw [RW.represents_hom_app]
  funext d
  have hg : componentMap g.hom.left d = c := by
    change componentMap (b.hom.left ≫ (componentInclusion RW.scheme c).hom.left) d = c
    rw [componentMap_comp]
    exact PrimeLocalBases.componentMap_componentInclusion RW.scheme c _
  change (WithAwayLevel.classTowerPullback Dat P hAway compatibility g).app W
    RW.universalClass d = _
  rw [WithAwayLevel.classTowerPullback_app_eq Dat P hAway compatibility g W _ d c hg, ← hx]
  have hcomp : componentHomTo g d c hg = componentInclusion Y d ≫ b := by
    apply ObjectProperty.hom_ext
    apply Over.OverMorphism.ext
    symm
    apply componentHomTo_unique g.hom.left d c hg
    exact Category.assoc _ _ _
  rw [hcomp]
  rfl

private theorem represents_levelMap
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W) (u : Y ⟶ RU.scheme) :
    RW.represents.hom.app (op Y) (ULift.up (u ≫ RU.levelMap f RW)) =
      ((tower).obj (op Y)).map f (RU.represents.hom.app (op Y) (ULift.up u)) := by
  let u' : (uliftYoneda.{1}.obj RU.scheme).obj (op Y) := ULift.up u
  have hmap := congrArg (fun η : uliftYoneda.{1}.obj RU.scheme ⟶ uliftYoneda.{1}.obj RW.scheme =>
    η.app (op Y) u') (RU.uliftYoneda_map_levelMap f RW)
  change ULift.up (u ≫ RU.levelMap f RW) = RW.represents.inv.app (op Y)
    (((tower).obj (op Y)).map f (RU.represents.hom.app (op Y) (ULift.up u))) at hmap
  rw [hmap]
  exact Iso.inv_hom_id_apply (RW.represents.app (op Y)) _

/-- Over a connected component of the coarse representing scheme, the refinement cover
factors through the level map, so the restricted level map is surjective. -/
private theorem levelMap_component_surjective
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W)
    (c : _root_.ConnectedComponents RW.scheme.obj.left) :
    Surjective
      (pullback.snd (RU.levelMap f RW).hom.left (componentInclusion RW.scheme c).hom.left) := by
  let S := component RW.scheme c
  let ι := componentInclusion RW.scheme c
  obtain ⟨x, hx⟩ := Quotient.exists_rep (RW.universalClass c)
  let R := TameRefinementCover.ofLevel x.level f
  let z := R.cover.obj.hom
  let Z : PrimeLocalBases K p :=
    ⟨Over.mk (z ≫ S.obj.hom), LocallyOfFiniteType.isLocallyNoetherian z⟩
  let zS : Z ⟶ S := ObjectProperty.homMk (Over.homMk z rfl)
  let eZ : Over.mk zS.hom.left ⟶ R.cover.obj := Over.homMk (𝟙 _) (Category.id_comp _)
  let vZ := liftClass R zS eZ
  let u : Z ⟶ RU.scheme := (RU.represents.inv.app (op Z) vZ).down
  have hu : RU.represents.hom.app (op Z) (ULift.up u) = vZ :=
    Iso.inv_hom_id_apply (RU.represents.app (op Z)) vZ
  have hu' : u ≫ RU.levelMap f RW = zS ≫ ι := by
    apply ULift.up_injective
    apply (RW.represents.app (op Z)).toEquiv.injective
    change RW.represents.hom.app (op Z) (ULift.up (u ≫ RU.levelMap f RW)) =
      RW.represents.hom.app (op Z) (ULift.up (zS ≫ ι))
    rw [represents_levelMap, hu, liftClass_translate, represents_component RW c zS x hx]
  let q := pullback.lift u.hom.left z (congrArg (fun m => m.hom.left) hu')
  have hq : q ≫ pullback.snd (RU.levelMap f RW).hom.left ι.hom.left = z :=
    pullback.lift_snd _ _ _
  have : Surjective z := R.surjective_cover
  have : Surjective (q ≫ pullback.snd (RU.levelMap f RW).hom.left ι.hom.left) := hq ▸ this
  exact Surjective.of_comp q _

/-- **Surjective level maps.** For every arrow `f : U ⟶ W` of tame levels and all
representing schemes at `U` and `W`, the induced morphism of integral Harris moduli schemes
is surjective. -/
theorem integralLevelMap_surjective
    (RU : IntegralRepresentation Dat P hAway compatibility U)
    (RW : IntegralRepresentation Dat P hAway compatibility W) (f : U ⟶ W) :
    Surjective (RU.levelMap f RW).hom.left :=
  IsZariskiLocalAtTarget.of_openCover (P := @Surjective) (componentOpenCover RW.scheme.obj.left)
    (fun c => levelMap_component_surjective RU RW f c)

end LevelMap

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres
import Batteries.Tactic.OpenPrivate
import Langlands.Shimura.PEL.HarrisKottwitzTameRefinementClasses
import Langlands.Shimura.PEL.HarrisTaylorCMNormalActions
import Langlands.AlgebraicGeometry.FiniteFreeSchemeActionRelation

open private frame_right_injective from Langlands.Shimura.PEL.HarrisKottwitzTameRefinementFibres

/-! # The free deck action for integral Harris levels -/

noncomputable section

open CategoryTheory Opposite AlgebraicGeometry NumberField
open Langlands.AbelianScheme Langlands.AbelianScheme.PolarizedFiniteLevel
open Langlands.AlgebraicGeometry Langlands.AlgebraicGeometry.FiniteEtale
open Langlands.Shimura.PEL
open scoped TensorProduct

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 850000

namespace Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

open HarrisTaylorCMWeilLevel (HarrisGeometricPoint)

variable {E K A : Type}
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    [Ring A] [Algebra E A] [Algebra K A] [IsScalarTower E K A]
    [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
    {n : ℕ} {D : CentralSimpleUnitaryData E K A n}
    {L : Type} [Field L] [NumberField L] [IsCMField L]
    [Algebra.IsQuadraticExtension ℚ L]
    {j : L →+* K} {τ₀ : L →+* ℂ}
    {C : HarrisSignatureCharts D.toSecondKindInvolution n (harrisCMSection E j τ₀)}
    {p : ℕ} [Fact p.Prime] {Dat : HarrisKottwitzPrimeLocalDatum D C p}
    {P : Prerequisites.{0}} {h : Global.RationalProfiniteIntegerAdeleComparison}
    {hAway : Global.PrimeToRationalProfiniteIntegerAdeleComparison h p}
    {compatibility : RelativeFiniteWeilTransitionStatement.{0}}

local notation "G" => TameGroup D p
local notation "R" => Global.PrimeToFiniteAdeles p
local notation "V" => R ⊗[ℚ] A
set_option quotPrecheck false in
local notation "tower" => WithAwayLevel.classTowerPresheaf Dat P hAway compatibility

omit [IsScalarTower E K A] [IsScalarTower ℚ K A] [Fact p.Prime] in
private theorem TameOrbit.translate_eq_of_coset {U W : TameLevel D p} {M : Type}
    (f g : U ⟶ W) (hfg : f.element⁻¹ * g.element ∈ W.subgroup) (q : TameOrbit U M) :
    translate f q = translate g q := by
  let := precomposition (D := D) (p := p) M
  induction q using Quotient.inductionOn with
  | h η =>
    change RightOrbit.mk W.subgroup (right η f.element) =
      RightOrbit.mk W.subgroup (right η g.element)
    exact (RightOrbit.mk_eq_mk W.subgroup _ _).mpr
      ⟨f.element⁻¹ * g.element, hfg, by rw [right_mul, mul_inv_cancel_left]⟩

private theorem classTower_map_eq_of_coset {U W : TameLevel D p} (f g : U ⟶ W)
    (hfg : f.element⁻¹ * g.element ∈ W.subgroup) :
    (tower).flip.map f = (tower).flip.map g := by
  ext T q
  funext c
  let F := WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
    (s := (PrimeLocalBases.component (unop T) c).obj.hom)
    (hAway := hAway) (compatibility := compatibility)
  change F.map f (q c) = F.map g (q c)
  induction q c using Quotient.inductionOn with
  | h x =>
    change Quotient.mk _ (x.translate f) = Quotient.mk _ (x.translate g)
    apply congrArg (Quotient.mk _)
    rcases x with ⟨X, η⟩
    change WithAwayLevel.mk X (η.translate f) = WithAwayLevel.mk X (η.translate g)
    congr 1
    exact AwayLevel.ext_orbit (fun a => TameOrbit.translate_eq_of_coset f g hfg (η.orbit a))

/-- The residual group of a normal inclusion of compact open tame levels. -/
abbrev TameResidualGroup (U W : TameLevel D p) := W.subgroup ⧸ U.subgroup.subgroupOf W.subgroup

instance tameResidualGroup_finite (U W : TameLevel D p) : Finite (TameResidualGroup U W) := by
  let : FiniteDimensional K A := D.finite
  let : Module.Finite ℚ A := Module.Finite.trans K A
  let : CompactSpace W.subgroup := isCompact_iff_compactSpace.mp W.isCompact
  apply Subgroup.quotient_finite_of_isOpen
  exact U.openSubgroup.isOpen.preimage continuous_subtype_val

variable {U W : TameLevel D p}

section Normal

variable (hle : U.subgroup ≤ W.subgroup)
    [(U.subgroup.subgroupOf W.subgroup).Normal]

set_option quotPrecheck false in
local notation "invArrow" g => CompactOpenLevel.normalInverseArrow W U hle g
set_option quotPrecheck false in
local notation "forget" => CompactOpenLevel.inclusion hle

section Connected

variable {S : Scheme.{0}} [IsLocallyNoetherian S] [ConnectedSpace S]
    {s : S ⟶ Spec (.of (PrimeLocalRingOfIntegers K p))}
set_option quotPrecheck false in
local notation "classes" => WithAwayLevel.connectedClassTower (Dat := Dat) (P := P)
  (s := s) (hAway := hAway) (compatibility := compatibility)

/-- A normal translation fixing a fine class belongs to the fine level when
coarse level automorphisms satisfy the smallness condition. -/
theorem normalInverseArrow_mem_of_fixedClass (hW : TameLevelSufficientlySmall D p W)
    (g : W.subgroup) (q : (classes).obj U) (hq : (classes).map (invArrow g) q = q) :
    (g : G) ∈ U.subgroup := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep q
  obtain ⟨e⟩ : Nonempty (WithAwayLevel.Iso (x.translate (invArrow g)) x) := Quotient.exact hq
  have hc : ∀ a, ((x.translate (invArrow g)).translate forget).level.orbit a =
      (x.translate forget).level.orbit a := by
    intro a
    change TameOrbit.translate forget (TameOrbit.translate (invArrow g) (x.level.orbit a)) = _
    rw [TameOrbit.translate_comp]
    apply TameOrbit.translate_eq_of_coset
    change (((g : G)⁻¹ * 1)⁻¹ * 1) ∈ W.subgroup
    simp
  let eW : WithAwayLevel.Iso (x.translate forget) (x.translate forget) :=
    { tupleIso := e.tupleIso
      orbit_eq a := (congrArg (TameOrbit.postcomp (e.tupleIso.awayMap a)) (hc a)).symm.trans
        ((e.translate forget).orbit_eq a) }
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  have he := e.orbit_eq a
  change TameOrbit.postcomp (eW.tupleIso.awayMap a)
    (TameOrbit.translate (invArrow g) (x.level.orbit a)) = x.level.orbit a at he
  rw [eW.awayMap_eq_id_of_small hW a] at he
  change TameOrbit.postcomp id _ = _ at he
  rw [TameOrbit.postcomp_id] at he
  obtain ⟨η, hη⟩ := x.level.represented a
  rw [hη] at he
  let := precomposition (D := D) (p := p) (x.tuple.AwayTate a)
  let u : V → x.tuple.AwayTate a := fun x => η.1 x
  change RightOrbit.mk U.subgroup (right u ((g : G)⁻¹)) = RightOrbit.mk U.subgroup u at he
  obtain ⟨v, hv, heq⟩ := (RightOrbit.mk_eq_mk U.subgroup _ _).mp he
  rw [right_mul] at heq
  have hg := frame_right_injective _ η ((right_one u).trans heq)
  have hvg : v = (g : G) := by
    calc
      v = (g : G) * ((g : G)⁻¹ * v) := by rw [mul_inv_cancel_left]
      _ = g := by rw [← hg, mul_one]
  exact hvg ▸ hv

/-- Two fine classes over a connected base with the same coarse class differ
by inverse right translation by an element of the coarse level. -/
theorem exists_normalInverseArrow_of_equal_coarse (x y : (classes).obj U)
    (hxy : (classes).map forget x = (classes).map forget y) :
    ∃ g : W.subgroup, (classes).map (invArrow g) x = y := by
  obtain ⟨x, rfl⟩ := Quotient.exists_rep x
  obtain ⟨y, rfl⟩ := Quotient.exists_rep y
  obtain ⟨e⟩ : Nonempty (WithAwayLevel.Iso (y.translate forget) (x.translate forget)) :=
    Quotient.exact hxy.symm
  let a : HarrisGeometricPoint S := Classical.arbitrary _
  let η : x.tuple.AwayLevel hAway compatibility U := e.moveRefinement.val
  have ha := congrArg (fun ℓ => ℓ.orbit a) e.moveRefinement.property
  change TameOrbit.translate forget (η.orbit a) = TameOrbit.translate forget (x.level.orbit a) at ha
  obtain ⟨r, hr⟩ := η.represented a
  obtain ⟨t, ht⟩ := x.level.represented a
  rw [hr, ht] at ha
  change TameOrbit.mk W (fun z => r.1 (z * 1)) =
    TameOrbit.mk W (fun z => t.1 (z * 1)) at ha
  simp only [mul_one] at ha
  let := precomposition (D := D) (p := p) (x.tuple.AwayTate a)
  symm at ha
  change RightOrbit.mk W.subgroup (fun z => t.1 z) =
    RightOrbit.mk W.subgroup (fun z => r.1 z) at ha
  obtain ⟨v, hv, hvr⟩ := (RightOrbit.mk_eq_mk W.subgroup _ _).mp ha
  let g : W.subgroup := ⟨v⁻¹, W.subgroup.inv_mem hv⟩
  have ha' : (x.level.translate (invArrow g)).orbit a = η.orbit a := by
    change TameOrbit.translate (invArrow g) (x.level.orbit a) = η.orbit a
    rw [hr, ht]
    change RightOrbit.mk U.subgroup (right (fun z => t.1 z) (v⁻¹)⁻¹) = _
    rw [inv_inv, ← hvr]
    rfl
  have heq : x.level.translate (invArrow g) = η := by
    apply AwayLevel.ext_orbit
    intro b
    obtain ⟨γ⟩ := geometricPathExists a.hom b.hom a.finiteFibers b.finiteFibers
    rw [← (x.level.translate (invArrow g)).transport γ, ← η.transport γ, ha']
  refine ⟨g, ?_⟩
  change Quotient.mk _ (WithAwayLevel.mk x.tuple (x.level.translate (invArrow g))) =
    Quotient.mk _ y
  rw [heq]
  exact Quotient.sound ⟨e.moveRefinementIso.symm⟩

end Connected

end Normal

namespace IntegralRepresentation

variable {Z : TameLevel D p}

/-- Passing to the represented point after a level map applies the corresponding
level arrow to its Harris class. -/
theorem class_comp_levelMap (r : IntegralRepresentation Dat P hAway compatibility U)
    (f : U ⟶ W) (r' : IntegralRepresentation Dat P hAway compatibility W)
    {T : PrimeLocalBases K p} (a : T ⟶ r.scheme) :
    r'.represents.hom.app (op T) (ULift.up (a ≫ r.levelMap f r')) =
      ((tower).obj (op T)).map f (r.represents.hom.app (op T) (ULift.up a)) := by
  have hh : uliftYoneda.{1}.map (r.levelMap f r') ≫ r'.represents.hom =
      r.represents.hom ≫ (tower).flip.map f := by
    rw [r.uliftYoneda_map_levelMap, Category.assoc, Category.assoc, Iso.inv_hom_id,
      Category.comp_id]
  let x : (uliftYoneda.{1}.obj r.scheme).obj (op T) := ULift.up a
  exact congrArg (fun t :
    (uliftYoneda.{1}.obj r.scheme).obj (op T) ⟶
      (integralLevelFunctor Dat P hAway compatibility W).obj (op T) => t x)
    (NatTrans.congr_app hh (op T))

private theorem levelMap_comp (r : IntegralRepresentation Dat P hAway compatibility U)
    (f : U ⟶ W) (r' : IntegralRepresentation Dat P hAway compatibility W)
    (g : W ⟶ Z) (r'' : IntegralRepresentation Dat P hAway compatibility Z) :
    r.levelMap (f ≫ g) r'' = r.levelMap f r' ≫ r'.levelMap g r'' := by
  apply ULift.up_injective
  apply (r''.represents.app (op r.scheme)).toEquiv.injective
  change r''.represents.hom.app _ _ = r''.represents.hom.app _ _
  rw [← Category.id_comp (r.levelMap (f ≫ g) r''), r.class_comp_levelMap,
    r'.class_comp_levelMap, ← Category.id_comp (r.levelMap f r'), r.class_comp_levelMap]
  exact ConcreteCategory.congr_hom (((tower).obj (op r.scheme)).map_comp f g) _

private theorem levelMap_id (r : IntegralRepresentation Dat P hAway compatibility U) :
    r.levelMap (𝟙 U) r = 𝟙 r.scheme := by
  apply ULift.up_injective
  apply (r.represents.app (op r.scheme)).toEquiv.injective
  change r.represents.hom.app _ _ = r.represents.hom.app _ _
  rw [← Category.id_comp (r.levelMap (𝟙 U) r), r.class_comp_levelMap]
  exact ConcreteCategory.congr_hom (((tower).obj (op r.scheme)).map_id U) _

variable (hle : U.subgroup ≤ W.subgroup) [(U.subgroup.subgroupOf W.subgroup).Normal]
    (r : IntegralRepresentation Dat P hAway compatibility U)

set_option quotPrecheck false in
local notation "invArrow" g => CompactOpenLevel.normalInverseArrow W U hle g

/-- Inverse right translation on the represented fine scheme. -/
def normalDeckMap (g : W.subgroup) : r.scheme ⟶ r.scheme := r.levelMap (invArrow g) r

/-- Forgetting to the coarse level is invariant under the deck maps. -/
theorem normalDeckMap_forget_class (g : W.subgroup) {T : PrimeLocalBases K p}
    (a : T ⟶ r.scheme) :
    ((tower).obj (op T)).map (CompactOpenLevel.inclusion hle)
        (r.represents.hom.app (op T) (ULift.up (a ≫ r.normalDeckMap hle g))) =
      ((tower).obj (op T)).map (CompactOpenLevel.inclusion hle)
        (r.represents.hom.app (op T) (ULift.up a)) := by
  let F := (tower).obj (op T)
  let f := CompactOpenLevel.inclusion hle
  rw [normalDeckMap, r.class_comp_levelMap]
  have he := classTower_map_eq_of_coset (Dat := Dat) (P := P) (hAway := hAway)
    (compatibility := compatibility) ((invArrow g) ≫ f) f (by
      change (((g : G)⁻¹ * 1)⁻¹ * 1) ∈ W.subgroup
      simp)
  have he' : F.map ((invArrow g) ≫ f) = F.map f := NatTrans.congr_app he (op T)
  rw [F.map_comp] at he'
  exact ConcreteCategory.congr_hom he' _

private theorem normalDeckMap_one : r.normalDeckMap hle 1 = 𝟙 r.scheme := by
  rw [normalDeckMap, CompactOpenLevel.normalInverseArrow_one, r.levelMap_id]

private theorem normalDeckMap_mul (g k : W.subgroup) :
    r.normalDeckMap hle (g * k) = r.normalDeckMap hle k ≫ r.normalDeckMap hle g := by
  rw [normalDeckMap, CompactOpenLevel.normalInverseArrow_mul, r.levelMap_comp]
  rfl

private def normalDeckIso (g : W.subgroup) : r.scheme.obj.left ≅ r.scheme.obj.left where
  hom := (r.normalDeckMap hle g).hom.left
  inv := (r.normalDeckMap hle g⁻¹).hom.left
  hom_inv_id := by
    change ((r.normalDeckMap hle g ≫ r.normalDeckMap hle g⁻¹).hom.left) = _
    rw [← r.normalDeckMap_mul hle, inv_mul_cancel, r.normalDeckMap_one]
    rfl
  inv_hom_id := by
    change ((r.normalDeckMap hle g⁻¹ ≫ r.normalDeckMap hle g).hom.left) = _
    rw [← r.normalDeckMap_mul hle, mul_inv_cancel, r.normalDeckMap_one]
    rfl

private def normalDeckHom : W.subgroup →* Aut r.scheme.obj.left where
  toFun g := Aut.of (r.normalDeckIso hle g)
  map_one' := Aut.ext (Iso.ext (congrArg (fun f => f.hom.left) (r.normalDeckMap_one hle)))
  map_mul' g k := Aut.ext (Iso.ext (congrArg (fun f => f.hom.left) (r.normalDeckMap_mul hle g k)))

/-- Inverse deck translations factor through the residual group. -/
def residualDeckHom : TameResidualGroup U W →* Aut r.scheme.obj.left :=
  QuotientGroup.lift _ (r.normalDeckHom hle) (by
    intro g hg
    rw [MonoidHom.mem_ker]
    apply Aut.ext
    apply Iso.ext
    change (r.normalDeckMap hle g).hom.left = _
    have he := classTower_map_eq_of_coset (Dat := Dat) (P := P) (hAway := hAway)
      (compatibility := compatibility) (invArrow g) (𝟙 U) (by
        have hmem : (g : G) ∈ U.subgroup := hg
        simpa using hmem)
    have hm : r.normalDeckMap hle g = 𝟙 r.scheme := by
      rw [← r.levelMap_id]
      unfold normalDeckMap
      apply (uliftYoneda.{1} (C := PrimeLocalBases K p)).map_injective
      rw [r.uliftYoneda_map_levelMap, r.uliftYoneda_map_levelMap, he]
    rw [hm]
    rfl)

@[simp] theorem residualDeckHom_mk (g : W.subgroup) :
    (r.residualDeckHom hle (QuotientGroup.mk g)).asIso.hom =
      (r.normalDeckMap hle g).hom.left := rfl

private theorem residualDeckHom_comp (g k : TameResidualGroup U W) :
    (r.residualDeckHom hle g).asIso.hom ≫ (r.residualDeckHom hle k).asIso.hom =
      (r.residualDeckHom hle (k * g)).asIso.hom := by
  rw [map_mul, Aut.mul_asIso, Iso.trans_hom]

private theorem residualDeckHom_eq_one_of_fixed (hW : TameLevelSufficientlySmall D p W)
    {T : Scheme.{0}} [Nonempty T] (a : T ⟶ r.scheme.obj.left) (q : TameResidualGroup U W)
    (hq : a ≫ (r.residualDeckHom hle q).asIso.hom = a) : q = 1 := by
  induction q using QuotientGroup.induction_on with
  | H g =>
    rw [residualDeckHom_mk] at hq
    let x := HarrisGeometricPoint.ofResidue T (Classical.arbitrary T)
    let b := x.hom ≫ a
    let B : PrimeLocalBases K p :=
      ⟨Over.mk (b ≫ r.structureMap), inferInstanceAs (IsLocallyNoetherian (Spec (.of x.Ω)))⟩
    let aB : B ⟶ r.scheme := ObjectProperty.homMk (Over.homMk b rfl)
    have hab : aB ≫ r.normalDeckMap hle g = aB := by
      ext
      change (x.hom ≫ a) ≫ (r.normalDeckMap hle g).hom.left = x.hom ≫ a
      rw [Category.assoc, hq]
    have hcls := r.class_comp_levelMap (invArrow g) r aB
    change r.represents.hom.app _ (ULift.up (aB ≫ r.normalDeckMap hle g)) = _ at hcls
    rw [hab] at hcls
    let c : _root_.ConnectedComponents B.obj.left :=
      _root_.ConnectedComponents.mk (IsLocalRing.closedPoint x.Ω)
    have hh := congrFun hcls.symm c
    exact (QuotientGroup.eq_one_iff g).mpr (normalInverseArrow_mem_of_fixedClass hle hW g _ hh)

/-- The residual deck action on the integral representative is free. -/
def residualDeckAction (hW : TameLevelSufficientlySmall D p W) :
    FiniteFreeSchemeAction (TameResidualGroup U W) r.scheme.obj.left where
  act q := (r.residualDeckHom hle q⁻¹).asIso
  one := by simp
  mul q k := by rw [r.residualDeckHom_comp hle, mul_inv_rev]
  free {T} _ a := by
    intro q k hqk
    have he := congrArg (· ≫ (r.residualDeckHom hle k).asIso.hom) hqk
    simp only [Category.assoc, r.residualDeckHom_comp hle, mul_inv_cancel, map_one,
      Aut.one_asIso, Iso.refl_hom, Category.comp_id] at he
    exact (mul_inv_eq_one.mp (r.residualDeckHom_eq_one_of_fixed hle hW a _ he)).symm

@[simp] theorem residualDeckAction_mk (hW : TameLevelSufficientlySmall D p W)
    (g : W.subgroup) : ((r.residualDeckAction hle hW).act (QuotientGroup.mk g)).hom =
      (r.normalDeckMap hle g⁻¹).hom.left := by
  change (r.residualDeckHom hle ((QuotientGroup.mk g : TameResidualGroup U W)⁻¹)).asIso.hom = _
  rw [← QuotientGroup.mk_inv, residualDeckHom_mk]

/-- Deck maps commute with the structure morphism. -/
theorem residualDeckAction_over (hW : TameLevelSufficientlySmall D p W)
    (q : TameResidualGroup U W) :
    ((r.residualDeckAction hle hW).act q).hom ≫ r.structureMap = r.structureMap := by
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  rw [r.residualDeckAction_mk hle hW g]
  exact Over.w (r.normalDeckMap hle g⁻¹).hom

end IntegralRepresentation

#print axioms TameOrbit.translate_eq_of_coset
#print axioms classTower_map_eq_of_coset
#print axioms frame_right_injective
#print axioms normalInverseArrow_mem_of_fixedClass
#print axioms exists_normalInverseArrow_of_equal_coarse
#print axioms IntegralRepresentation.class_comp_levelMap
#print axioms IntegralRepresentation.levelMap_comp
#print axioms IntegralRepresentation.levelMap_id
#print axioms IntegralRepresentation.normalDeckMap_forget_class
#print axioms IntegralRepresentation.normalDeckMap_one
#print axioms IntegralRepresentation.normalDeckMap_mul
#print axioms IntegralRepresentation.residualDeckHom_mk
#print axioms IntegralRepresentation.residualDeckHom_comp
#print axioms IntegralRepresentation.residualDeckHom_eq_one_of_fixed
#print axioms IntegralRepresentation.residualDeckAction
#print axioms IntegralRepresentation.residualDeckAction_mk
#print axioms IntegralRepresentation.residualDeckAction_over

end Langlands.Shimura.CentralSimpleUnitaryData.HarrisKottwitzPrimeLocalTuple

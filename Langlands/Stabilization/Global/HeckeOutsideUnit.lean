import Langlands.Stabilization.Global.HeckeLinkEvaluation
import Langlands.Stabilization.Geometric.CentralHeightLift
import Langlands.Stabilization.Geometric.Descent.IntegralLevels

/-! # The omitted hyperspecial factors in an ordinary transfer -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6000
set_option maxHeartbeats 4000000
open CategoryTheory AlgebraicGeometry Filter
open scoped Classical Pointwise CategoryTheory.MonObj
open Langlands.Global Langlands.GroupScheme Langlands.Endoscopy.Global
open Langlands.Stabilization.Geometric Langlands.TraceFormula.Ordinary CentralFibre
open Langlands.Stabilization.Ordinary.Spectral DiscreteInduction
open AdelicGroupPoints

namespace Langlands.Stabilization.Global.HeckeAuxiliaryRead
universe w
variable {F : Type} [Field F] [NumberField F]
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

section
variable {G : GlobalKGroup F} (D : DiscreteSystem.{w} G) (L : D.Level) (i : G.Index)

theorem level_iff (x : (awaySubgroup F (G.component i).G (L.test i).V)) :
    x ∈ (L.test i).K ↔ ∀ p ∉ L.finite, atPlace F _ (.inr p) x.val ∈ (L.levels i).L p := by
  have he : x ∈ (L.test i).K ↔ x.val ∈ (L.test i).K.map (awaySubgroup F (G.component i).G (L.test i).V).subtype := by
    exact ⟨fun h => ⟨x, h, rfl⟩, fun ⟨y, hy, hyx⟩ => (show y = x from Subtype.ext hyx) ▸ hy⟩
  rw [he, L.outside]
  refine ⟨fun h => h.2.2, fun h => ⟨?_, ?_, h⟩⟩
  · apply (InfiniteAdelicGroupPoints.completions F (G.component i).G).injective
    rw [map_one]
    funext v
    rw [InfiniteAdelicGroupPoints.completions_apply, ← atInfinitePlace_eq_atPlace_infinite]
    exact (mem_awaySubgroup F _ _).mp x.property _ (by rw [L.places]; exact L.arch v)
  · intro p hp
    exact (mem_awaySubgroup F _ _).mp x.property _ (by rw [L.places]; exact (L.finite_spec p).mp hp)

theorem central_coordinate {Z : GlobalCentralTorus G} (he : D.Z = Z) (v : Place F) (z : awayCenter (L.test i).V (D.component i).A.Z) :
    ∃ a : Z.LocalPoints v,
       ((G.localization v).component i).atPlace z.val.val = rationalPoints.map
        ((Z.localTorus v).embed ((G.localization v).index i)) a := by
  subst Z
  have hz : z.val.val ∈ (D.component i).A.Z := z.property
  obtain ⟨t, ht⟩ := (congrArg (fun H : Subgroup _ => z.val.val ∈ H) (D.image i)).mp hz
  let : IsAffine D.Z.Z.toGrp.X.left := D.Z.induced.isAffine
  obtain ⟨a, ha⟩ := D.Z.toPlacePoints_surjective v (atPlace F _ v t)
  refine ⟨a, ?_⟩
  rw [← ht, ← ComponentLocalization.fromPlacePoints_atPlace]
  change ((G.localization v).component i).fromPlacePoints
    (atPlace F _ v (AdelicGroupPoints.map F _ _ (D.Z.embed i) t)) = _
  rw [atPlace_map, ← ha, ← (centralHeight D.Z).1 i v,
    ComponentLocalization.fromPlacePoints_toPlacePoints]

theorem single_coordinate {Z : GlobalCentralTorus G} {χ : Z.Character} (he : D.Z = Z)
    (heχ : HEq D.ζ χ) (p : FinitePlace F) (hp : p ∉ L.finite)
    (a : Z.LocalPoints (.inr p)) :
    ∃ z : awayCenter (L.test i).V (D.component i).A.Z,
      ((G.localization (.inr p)).component i).atPlace z.val.val =
        rationalPoints.map ((Z.localTorus (.inr p)).embed ((G.localization (.inr p)).index i)) a ∧
      (∀ q : FinitePlace F, q ≠ p → ((G.localization (.inr q)).component i).atPlace z.val.val = 1) ∧
      ((D.component i).A.ζ (awayInclusion (L.test i).V (D.component i).A.Z z) : ℂ) =
        (χ.localCharacter (.inr p) a : ℂ) := by
  subst Z
  cases eq_of_heq heχ
  let : IsAffine D.Z.Z.toGrp.X.left := D.Z.induced.isAffine
  let t := ofPlace F D.Z.Z.toGrp (.inr p) (D.Z.toPlacePoints (.inr p) a)
  let y := D.Z.embedAdeles i t
  have h0 (v) (h : v ≠ .inr p) : atPlace F _ v y = 1 := by
    change atPlace F _ v (AdelicGroupPoints.map F _ _ (D.Z.embed i) t) = 1
    rw [atPlace_map, show atPlace F _ v t = 1 from atPlace_ofPlace_of_ne F _ _ _ h _, map_one]
  have hy : y ∈ (awaySubgroup F (G.component i).G (L.test i).V) := by
    apply (mem_awaySubgroup F _ _).mpr
    intro v hv
    apply h0
    rintro rfl
    rw [L.places] at hv
    exact hp ((L.finite_spec p).mpr hv)
  have hz : y ∈ (D.component i).A.Z := by rw [D.image]; exact ⟨t,rfl⟩
  refine ⟨⟨⟨y, hy⟩, hz⟩, ?_, ?_, D.character i t hz⟩
  · change ((G.localization (.inr p)).component i).atPlace y = _
    rw [← ComponentLocalization.fromPlacePoints_atPlace]
    change ((G.localization (.inr p)).component i).fromPlacePoints
      (atPlace F _ (.inr p) (AdelicGroupPoints.map F _ _ (D.Z.embed i) t)) = _
    rw [atPlace_map, show atPlace F _ (.inr p) t = _ from atPlace_ofPlace_same F _ _ _,
      ← (centralHeight D.Z).1 i (.inr p), ComponentLocalization.fromPlacePoints_toPlacePoints]
  · intro q hq
    change ((G.localization (.inr q)).component i).atPlace y = _
    rw [← ComponentLocalization.fromPlacePoints_atPlace, h0 _ (by simpa using hq), map_one]

end

variable {S : Setting F} {d : S.Datum} {R : Realization d}
  {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : TransferSetup R ζ}
  (E : TransferData T)

section
variable (D : DiscreteSystem.{w} T.aux.H) (L : D.Level)

abbrev Away := awaySubgroup F T.aux.group.G (L.test T.aux.index).V

def point (p : FinitePlace F) (y : Away D L) : (T.aux.localTarget (.inr p)).points :=
  ((T.aux.H.localization (.inr p)).component T.aux.index).atPlace y.val

def unitValue (p : FinitePlace F) (y : Away D L) : ℂ :=
  (T.target (.inr p)).eval () (point D L p y) (T.target.unit (some p))

def awayValue (y : Away D L) : ℂ :=
  let A := (D.component T.aux.index).A
  let M := L.test T.aux.index
  awayUnit M.K (awayCenter M.V A.Z) (A.ζ.comp (awayInclusion M.V A.Z)) y

/-- Local alignment of the two outside levels. -/
def SameLevel : Prop :=
  ∀ p ∉ L.finite, ∀ y : Away D L,
    atPlace F _ (.inr p) y.val ∈ (L.levels T.aux.index).L p ↔
      point D L p y ∈ (T.target (.inr p)).K ()

theorem away_iff (h : SameLevel D L) (y : Away D L) :
    y ∈ (L.test T.aux.index).K ↔ ∀ p ∉ L.finite, point D L p y ∈ (T.target (.inr p)).K () := by
  rw [level_iff]
  exact forall_congr' fun p => forall_congr' fun hp => h p hp y

variable (hz : D.Z = T.central.torus) (hχ : HEq D.ζ T.targetCharacter)
  (hv : E.exceptional ⊆ L.V) (h : SameLevel D L)

include hz hv h in
theorem zero_factor (p : FinitePlace F) (hp : p ∉ L.finite) (y : Away D L)
    (hy : unitValue D L p y = 0) : awayValue D L y = 0 := by
  by_contra hn
  obtain ⟨k,hk,z,hs,rfl⟩ := Set.mem_mul.mp (mem_mul_of_awayUnit_ne_zero hn)
  obtain ⟨a, ha⟩ := central_coordinate D L T.aux.index hz (.inr p) ⟨z, hs⟩
  have he : point D L p (k * z) = point D L p k * (T.target (.inr p)).embed () a := by
    unfold point
    rw [Subgroup.coe_mul, map_mul]
    exact congrArg (_ * ·) ha
  have hu := T.target.unit_spec (E.targetGood p (fun e => hp ((L.finite_spec p).mpr (hv e)))).1
  unfold unitValue at hy
  rw [he, LocalTestData.unit_value _ hu _ _ ((away_iff D L h k).mp hk p hp)] at hy
  exact Units.ne_zero _ hy

include hz hχ hv in
theorem remove_factor (p : FinitePlace F) (hp : p ∉ L.finite) (y : Away D L)
    (hy : unitValue D L p y ≠ 0) :
    ∃ w : Away D L, point D L p w ∈ (T.target (.inr p)).K () ∧
      (∀ q, q ≠ p → point D L q w = point D L q y) ∧
      awayValue D L y = unitValue D L p y * awayValue D L w := by
  let A := (D.component T.aux.index).A
  let M := L.test T.aux.index
  have hu := T.target.unit_spec (E.targetGood p (fun e => hp ((L.finite_spec p).mpr (hv e)))).1
  obtain ⟨a, ha⟩ := (hu ()).2 (point D L p y) hy
  obtain ⟨z, hzp, hzq, he⟩ := single_coordinate D L T.aux.index hz hχ p hp a
  refine ⟨z.val * y, ?_, ?_, ?_⟩
  · unfold point
    rw [Subgroup.coe_mul, map_mul, hzp]
    exact ha
  · intro q hq
    unfold point
    rw [Subgroup.coe_mul, map_mul, hzq q hq, one_mul]
  · have hx := (hu ()).1 _ ha
    rw [LocalTestData.eval_central] at hx
    have hu' : unitValue D L p y = (T.targetCharacter.localCharacter (.inr p) a : ℂ) := by
      rw [Units.val_inv_eq_inv_val] at hx
      have hc := congrArg (((T.target (.inr p)).χ a : ℂ) * ·) hx
      rw [mul_inv_cancel_left₀ (Units.ne_zero _), mul_one] at hc
      exact hc
    have ho := isEquivariant_awayUnit (ζ := A.ζ.comp (awayInclusion M.V A.Z))
      (awayCenter_central M.V A.Z A.central) M.unramified z y
    change awayValue D L (z.val * y) =
      ((A.ζ (awayInclusion M.V A.Z z)) : ℂ)⁻¹ * awayValue D L y at ho
    rw [ho, hu', he, mul_inv_cancel_left₀ (Units.ne_zero _)]

def omitted (y : Away D L) (i : Block F) : ℂ :=
  if i ∈ blocks L.V then 1 else (Coordinates.target T).block y.val i (T.target.unit i)

theorem some_outside (p : FinitePlace F) (hp : p ∉ L.finite) (y : Away D L) :
    omitted D L y (some p) = unitValue D L p y :=
  ite_eq_right (fun h => hp ((L.finite_spec p).mpr ((some_mem_blocks L.V p).mp h)))

include hz hχ hv h in
theorem product_away (J : Finset (Block F)) (y : Away D L)
    (hy : ∀ p ∉ L.finite, some p ∉ J → point D L p y ∈ (T.target (.inr p)).K ()) :
    ∏ i ∈ J, omitted D L y i = awayValue D L y := by
  induction J using Finset.induction_on generalizing y with
  | empty =>
    have hk := (away_iff D L h y).mpr fun p hp => hy p hp (Finset.notMem_empty _)
    let A := (D.component T.aux.index).A
    let M := L.test T.aux.index
    have he := awayUnit_mul (ζ := A.ζ.comp (awayInclusion M.V A.Z))
      M.unramified hk (1 : awayCenter M.V A.Z)
    simpa [awayValue, M, A] using he.symm
  | @insert i J hi ih =>
    rw [Finset.prod_insert hi]
    by_cases hm : i ∈ blocks L.V
    · rw [show omitted D L y i = 1 from ite_eq_left hm, one_mul]
      apply ih
      intro p hp hj
      exact hy p hp (fun e => (Finset.mem_insert.mp e).elim (fun he =>
        hp ((L.finite_spec p).mpr ((some_mem_blocks _ p).mp (he.symm ▸ hm)))) hj)
    cases i with
    | none => exact (hm (none_mem_blocks _)).elim
    | some p =>
      have hp : p ∉ L.finite := fun e => hm ((some_mem_blocks _ p).mpr ((L.finite_spec p).mp e))
      rw [some_outside D L p hp]
      by_cases hy0 : unitValue D L p y = 0
      · rw [hy0, zero_mul, zero_factor E D L hz hv h p hp y hy0]
      obtain ⟨w, hw, hq, he⟩ := remove_factor E D L hz hχ hv p hp y hy0
      have hw' : ∀ q ∉ L.finite, some q ∉ J → point D L q w ∈ (T.target (.inr q)).K () := by
        intro q hq' hj
        by_cases e : q = p
        · subst q
          exact hw
        rw [hq q e]
        exact hy q hq' (fun he => (Finset.mem_insert.mp he).elim (mt Option.some.inj e) hj)
      rw [he, ← ih w hw']
      refine congrArg (_ * ·) (Finset.prod_congr rfl ?_)
      intro i hi'
      by_cases hmem : i ∈ blocks L.V
      · rw [omitted, omitted, ite_eq_left hmem, ite_eq_left hmem]
      cases i with
      | none => exact (hmem (none_mem_blocks _)).elim
      | some q =>
        have hq' : q ∉ L.finite := fun e => hmem ((some_mem_blocks _ q).mpr ((L.finite_spec q).mp e))
        rw [some_outside D L q hq', some_outside D L q hq', unitValue, unitValue,
          hq q (fun e => hi (e ▸ hi'))]

include hz hχ hv h in
theorem outside_target (x : domain (D.component T.aux.index).A.Z) :
    Outside (fun i => (Coordinates.target T).block x.val i) T.target.unit
      (blocks L.V) (outsideUnit (L.test T.aux.index) x) := by
  let M := L.test T.aux.index
  let y : Away D L := awayPart F _ M.V x.val
  have hf := eventually_cofinite.mp ((L.levels T.aux.index).eventual y.val)
  refine ⟨hf.toFinset.image some, fun J hJ => ?_⟩
  have hy : ∀ p ∉ L.finite, some p ∉ J → point D L p y ∈ (T.target (.inr p)).K () := by
    intro p hp hj
    apply (h p hp y).mp
    by_contra hn
    exact hj (hJ (Finset.mem_image.mpr ⟨p, hf.mem_toFinset.mpr hn, rfl⟩))
  refine Eq.trans ?_ (product_away E D L hz hχ hv h J y hy)
  apply Finset.prod_congr rfl
  intro i _
  unfold omitted
  split
  · rfl
  next hi =>
    cases i with
    | none => exact (hi (none_mem_blocks _)).elim
    | some p =>
      have hp : Sum.inr p ∉ M.V := by
        rw [show M.V = L.V from L.places _]
        exact mt (some_mem_blocks _ p).mpr hi
      let a := (T.aux.H.localization (.inr p)).component T.aux.index
      have he : a.atPlace y.val = a.atPlace x.val := by
        rw [← ComponentLocalization.fromPlacePoints_atPlace, ← ComponentLocalization.fromPlacePoints_atPlace]
        exact congrArg a.fromPlacePoints (atPlace_awayPart_of_notMem F _ _ hp x.val)
      exact congrArg (fun z => (T.target (.inr p)).eval () z (T.target.unit (some p))) he.symm

end

section
variable {H : GlobalKGroup F} {D₀ : DiscreteSystem.{w} S.G} {P : TransferSetup R D₀.ζ}
  (e : H = P.aux.H)

/-- The component isomorphism induced by identifying the two groups. -/
def designated : (H.component (targetCoordinates P e).index).G ≅ P.aux.group.G := by
  subst H
  exact Iso.refl _

variable (D : DiscreteSystem.{w} H) (L : D.Level)

/-- Transport the level condition along the identification of the target. -/
def levelAgreement : Prop := by
  subst H
  exact SameLevel (T := P) D L

theorem outside_designated (Q : TransferData P) (hz : HEq D.Z P.central.torus)
    (hχ : HEq D.ζ P.targetCharacter) (hv : Q.exceptional ⊆ L.V)
    (h : levelAgreement (P := P) e D L)
    (x : domain (D.component (targetCoordinates P e).index).A.Z) :
    Outside (fun i => (targetCoordinates P e).block x.val i) P.target.unit (blocks L.V)
      (outsideUnit (L.test (targetCoordinates P e).index) x) := by
  subst H
  exact outside_target Q D L (eq_of_heq hz) hχ hv h x

theorem inside_designated (x : domain (D.component (targetCoordinates P e).index).A.Z)
    (i : blocks L.V) (g : P.target.Local i) :
    let M := L.test (targetCoordinates P e).index
    (targetCoordinates P e).block x.val i g = (targetCoordinates P e).block
      (ofPlaces F _ M.V (atPlaces F _ M.V x.val)) i g := by
  let U := targetCoordinates P e
  let M := L.test U.index
  let y := ofPlaces F _ M.V (atPlaces F _ M.V x.val)
  have he (v : Place F) (hv : v ∈ L.V) : (U.loc v).atPlace y = (U.loc v).atPlace x.val := by
    rw [← ComponentLocalization.fromPlacePoints_atPlace, ← ComponentLocalization.fromPlacePoints_atPlace]
    exact congrArg (U.loc v).fromPlacePoints
      (atPlace_ofPlaces F _ M.V ⟨v, (L.places U.index).symm ▸ hv⟩ (atPlaces F _ M.V x.val))
  rcases i with ⟨_ | p, hi⟩
  · have eq : (fun w => (U.loc (.inl w)).atPlace y) =
        (fun w => (U.loc (.inl w)).atPlace x.val) := funext fun w => he _ (L.arch w)
    exact congrArg (g (fun w => U.label (.inl w))).val eq.symm
  · exact congrArg (fun z => (P.target (.inr p)).eval (U.label (.inr p)) z g)
      (he _ ((some_mem_blocks _ p).mp hi)).symm

theorem block_designated {X : HeckeStage F} (B : X.G ≅ P.aux.group.G)
    (x : AdelicGroupPoints F (H.component (targetCoordinates P e).index).G)
    (y : AdelicGroupPoints F X.G)
    (he : AdelicGroupPoints.map F _ _ B.hom y =
      AdelicGroupPoints.map F _ _ (designated (P := P) e).hom x)
    (i : Block F) (g : P.target.Local i) :
    value P (localize (T := P) (X := X) B y) i g = (targetCoordinates P e).block x i g := by
  subst H
  have hx : AdelicGroupPoints.map F _ _ B.hom y = x := by
    rw [he]
    change x ≫ 𝟙 _ = x
    exact Category.comp_id _
  unfold localize
  rw [hx]
  cases i <;> rfl

end

section
variable {Y₁ Y₂ : Site.{w} F} {c : ProperClass Y₁.S} (P : Link Y₁ c Y₂)
  {X : HeckeStage F} (B : Chart P.transfer X) (C : HeckeComponent Y₂ X)

/-- The chart returns to the designated component and uses the same compact
subgroups at the finite places off each level. -/
structure Aligned : Prop where
  index : (targetCoordinates P.setup P.levels.group).index = C.index
  iso : eqToHom (congrArg (fun i => (Y₂.S.G.component i).G) index) ≫ C.iso.hom ≫ B.iso.hom =
    (designated (P := P.setup) P.levels.group).hom
  levels : ∀ j, levelAgreement (P := P.setup) P.levels.group Y₂.data (P.levels.targetLevel j)

theorem map_component (i : Y₂.S.G.Index) (hi : i = C.index)
    (x : domain (Y₂.data.component i).A.Z) :
    AdelicGroupPoints.map F _ _ B.iso.hom (componentPoint C i hi x) =
      AdelicGroupPoints.map F _ _ (eqToHom (congrArg (fun j => (Y₂.S.G.component j).G) hi) ≫
        C.iso.hom ≫ B.iso.hom) x.val := by
  subst i
  rw [eqToHom_refl, Category.id_comp, Realization.QuasiSplitAuxiliary.Attached.Hom.adelic_comp]
  rfl

theorem aligned_compatible (h : Aligned P B C) : Compatible P B C := by
  let U := targetCoordinates P.setup P.levels.group
  have hb (x : domain (Y₂.data.component U.index).A.Z) (i : Block F) (g : P.setup.target.Local i) :
      value P.setup (localize (T := P.setup) (X := X) B.iso (componentPoint C U.index h.index x)) i g =
        U.block x.val i g := by
    apply block_designated (P := P.setup) (X := X) P.levels.group B.iso x.val _ _ i g
    rw [map_component P B C, h.iso]
  intro j
  let L := P.levels.targetLevel j
  have hp : L.V = P.levels.places j := (P.levels.target j).places
  refine ⟨h.index, ?_, ?_⟩
  · intro x
    rw [← hp, show value P.setup (localize (T := P.setup) (X := X) B.iso
      (componentPoint C U.index h.index x)) = (fun i => ⇑(U.block x.val i)) from
        funext fun i => funext (hb x i)]
    exact outside_designated P.levels.group Y₂.data L P.transfer P.levels.torus
      P.levels.character (hp.symm ▸ P.levels.outside j) (h.levels j) x
  · intro x _ i g
    rw [hb x i g]
    exact inside_designated (P := P.setup) P.levels.group Y₂.data L x
      ⟨i, hp.symm ▸ i.property⟩ g

end
end Langlands.Stabilization.Global.HeckeAuxiliaryRead

namespace Langlands.Stabilization.Global
open HeckeAuxiliaryRead
universe w
attribute [local instance] RationalTest.component_affine RationalTest.component_finiteType
  DiscreteCoverage.componentAffineHom DiscreteComponent.haar

/-- The normalized outside unit and the comparison at every level of an aligned link. -/
def HeckeOutsideUnitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F],
    (∀ {S : Setting F} {d : S.Datum} {R : Realization d}
      {Z : GlobalCentralTorus S.G} {ζ : Z.Character} {T : TransferSetup R ζ}
      (E : TransferData T) (D : DiscreteSystem.{w} T.aux.H) (L : D.Level),
      D.Z = T.central.torus → HEq D.ζ T.targetCharacter → E.exceptional ⊆ L.V →
      SameLevel (T := T) D L → ∀ x : domain (D.component T.aux.index).A.Z,
        Outside (fun i => (Coordinates.target T).block x.val i) T.target.unit
          (blocks L.V) (outsideUnit (L.test T.aux.index) x)) ∧
    ∀ {Y₁ Y₂ : Site.{w} F} {c : ProperClass Y₁.S} (P : Link Y₁ c Y₂)
      {X : HeckeStage F} (B : Chart P.transfer X) (C : HeckeComponent Y₂ X),
      Aligned P B C → Compatible P B C ∧
        ∀ j (g : P.setup.target.At (P.levels.places j)),
          C.extend (B.read (P.transfer.stable.family.includeAt
            (P.transfer.stage (P.levels.outside j)) g)) = (P.levels.target j).adelic g

end Langlands.Stabilization.Global

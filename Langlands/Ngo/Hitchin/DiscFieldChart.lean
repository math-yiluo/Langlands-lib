import Langlands.Ngo.Hitchin.DiscSpringerEquivalence

/-! # Restricting Lie and characteristic coordinates to the prescribed fibre -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj
open Langlands.GroupScheme.SchemeAction.InvariantPullback
open CategoryTheory.Limits

namespace Langlands.Ngo.Hitchin
open DiscFrames TwistBaseChange
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action

namespace HiggsFiber

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  {D : Scheme.{u}} {u : D ⟶ (family X S).left} {W : Over D}

local notation "Z₀" => fieldSpace a χ h
local notation "F₀" => Over.map (Over.hom (family X S))

lemma originalField_injective :
    Function.Injective (originalField (i := u) (T := W) (a := a) h) :=
  (project_injective χ a).comp (point u Z₀ W).injective

variable (h a) in
/-- Characterize the pointwise image of the fixed field space after any pullback. -/
theorem originalField_range (u : D ⟶ (family X S).left)
    (x : (F₀).obj ((Over.map u).obj W) ⟶ V) :
    x ≫ χ = parameterAt a ((Over.map u).obj W) ↔
      ∃ y : W ⟶ (Over.pullback u).obj Z₀, originalField h y = x := by
  constructor
  · intro hx
    have h₁ : x.left ≫ χ.left = ((Over.map u).obj W).hom ≫ a.left :=
      congrArg Over.Hom.left hx
    let z : (Over.map u).obj W ⟶ Z₀ :=
      Over.homMk (pullback.lift _ _ h₁) (pullback.lift_snd _ _ _)
    refine ⟨(point u Z₀ W).symm z, ?_⟩
    unfold originalField
    rw [Equiv.apply_symm_apply]
    exact Over.OverMorphism.ext (pullback.lift_fst _ _ _)
  · rintro ⟨y, rfl⟩
    exact originalField_char y

variable (P : HiggsFiber X a χ h) {U T K : Over (family X S).left} (i : K ⟶ U) (j : K ⟶ T)
local notation "r₀" => restrictFixed U.hom a h

/-- The field that the puncture transition must match, expressed before fixing
its characteristic. -/
theorem originalField_reference (p : Over.mk i.left ⟶ ((r₀).obj P).P.X) :
    originalField h ((point T.hom Z₀ _).symm (changeLeg i j ≫
      point U.hom Z₀ _ (p ≫ ((r₀).obj P).a.hom))) = P.fieldAt (P.referencePoint i j p) := by
  unfold originalField
  rw [Equiv.apply_symm_apply]
  change project χ a (changeLeg i j ≫ point U.hom Z₀ _
    (p ≫ (Over.pullback U.hom).map P.liftField)) = _
  rw [point_map, ← Category.assoc]
  change project χ a (P.referencePoint i j p ≫ P.liftField) = _
  unfold fieldAt
  rw [← P.liftField_fac, ← Category.assoc]
  unfold fieldInclusion
  rw [(Over.mapPullbackAdj (family X S).hom).homEquiv_naturality_left_symm,
    Equiv.apply_symm_apply]
  rfl

end HiggsFiber

namespace DiscLoop
open HiggsFiber
variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
  {J' G' : GroupScheme (Spec (CommRingCat.of (PowerSeries k)))}

variable {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
  {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
  {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
  (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
  {u : (discSpec A).left ⟶ (family X S).left} {U : Over (family X S).left}
  (i : Over.mk ((puncture A).left ≫ u) ⟶ U) (θ : J' ⟶ G')

local notation "r₀" => HiggsFiber.restrictFixed U.hom a h
local notation "j₀" => inclusion A u
local notation "Z₀" => HiggsFiber.fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "F₀" => Over.map (Over.hom (family X S))
local notation "R₀" => Over.map (Over.hom (discSpec A))
local notation "W₀" => Over.map u

namespace Coordinates
variable {E P i θ} (c : Coordinates E P i θ) (D : SpringerDatum G')
    {C' : Over (Spec (CommRingCat.of (PowerSeries k)))} (φ : D.V ⟶ C')

/-- Coordinates on the ambient field bundle and the base. Only the field
coordinates need a naturality law for restriction to the characteristic fibre. -/
structure FieldChart where
  field : ∀ W : Over (discSpec A).left, ((F₀).obj ((W₀).obj W) ⟶ V) ≃ ((R₀).obj W ⟶ D.V)
  base : ∀ W : Over (discSpec A).left, ((F₀).obj ((W₀).obj W) ⟶ C) ≃ ((R₀).obj W ⟶ C')
  natural : ∀ {W T : Over (discSpec A).left} (f : W ⟶ T) (x : (F₀).obj ((W₀).obj T) ⟶ V),
    field W ((F₀).map ((W₀).map f) ≫ x) = (R₀).map f ≫ field T x
  equivariant : ∀ {W : Over (discSpec A).left} (g : W ⟶ (discGroup G' A).X)
      (x : (F₀).obj ((W₀).obj W) ⟶ V),
    field W (SchemeAction.act (H := G) b (baseChangePointsEquiv (family X S).hom G _
      (point u (G₀).X W (g ≫ c.d.inv.hom.hom))) x) = point (discSpec A).hom G'.X W g • field W x
  characteristic : ∀ {W : Over (discSpec A).left} (x : (F₀).obj ((W₀).obj W) ⟶ V),
    base W (x ≫ χ) = field W x ≫ φ
  parameter : ∀ W, base W (parameterAt a ((W₀).obj W)) = toUnit _ ≫ D.gamma ≫ φ
  reference : field _ (P.fieldAt (P.referencePoint i j₀ c.p)) = toUnit _ ≫ D.gamma

namespace FieldChart
variable {c D φ} (q : c.FieldChart D φ)

/-- Restrict the ambient coordinates to the actual scheme of fields. -/
def inclusion : (Over.pullback u).obj Z₀ ⟶ (Over.pullback (discSpec A).hom).obj D.V :=
  (point (discSpec A).hom D.V _).symm (q.field _
    (originalField h (𝟙 ((Over.pullback u).obj Z₀))))

theorem value {W : Over (discSpec A).left} (y : W ⟶ (Over.pullback u).obj Z₀) :
    point (discSpec A).hom D.V W (y ≫ q.inclusion) = q.field W (originalField h y) := by
  unfold inclusion
  rw [(Over.mapPullbackAdj (discSpec A).hom).homEquiv_naturality_left_symm y,
    Equiv.apply_symm_apply, ← q.natural, ← originalField_comp, Category.comp_id]

instance : Mono q.inclusion where
  right_cancellation {W} f g e := by
    apply originalField_injective (h := h) (a := a)
    apply (q.field W).injective
    rw [← q.value, ← q.value, e]

/-- The induced equivariant map with its reference equation. -/
def fields : c.Fields D where
  map := q.inclusion
  equivariant {T} g y := by
    apply (point (discSpec A).hom D.V _).injective
    rw [q.value, originalField_smul, q.equivariant, point_smul _ G' D.V, q.value]
  reference := by
    rw [q.value]
    exact (congrArg (q.field _) (originalField_reference P i j₀ c.p)).trans q.reference

/-- The characteristic diagram identifies the image on every test scheme. -/
theorem invariantFibre (hi : D.Invariant φ) : q.fields.InvariantFibre φ where
  mono := inferInstanceAs (Mono q.inclusion)
  invariant := hi
  range {W} z := by
    constructor
    · intro hz
      obtain ⟨v, hv⟩ := (q.field W).surjective (point (discSpec A).hom D.V W z)
      have hc : v ≫ χ = parameterAt a ((W₀).obj W) := by
        apply (q.base W).injective
        rw [q.characteristic, hv, hz, q.parameter]
      obtain ⟨y, hy⟩ := (originalField_range (h := h) (a := a) u v).mp hc
      refine ⟨y, (point (discSpec A).hom D.V W).injective ?_⟩
      exact (q.value y).trans ((congrArg (q.field W) hy).trans hv)
    · rintro ⟨y, rfl⟩
      change point (discSpec A).hom D.V W (y ≫ q.inclusion) ≫ φ = _
      rw [q.value, ← q.characteristic, originalField_char, q.parameter]

end FieldChart
end Coordinates
end DiscLoop
end Langlands.Ngo.Hitchin

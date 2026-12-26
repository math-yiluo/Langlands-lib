import Langlands.Ngo.Hitchin.DiscEvaluationBaseChange
import Langlands.Ngo.Hitchin.DiscSpringerEquivalence

/-! # Loop coordinates on the twisted scheme of fields -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry
open CategoryTheory.MonoidalCategory CategoryTheory.CartesianMonoidalCategory
open Langlands.GroupScheme Langlands.GroupScheme.FppfTorsor Langlands.GroupScheme.Loop
open scoped CategoryTheory.MonObj CategoryTheory.Obj

namespace Langlands.Ngo.Hitchin.DiscLoop
open DiscFrames TwistBaseChange HiggsFiber
open scoped HiggsPair

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1500000

attribute [local instance] TwistBaseChange.action

section Comparison
variable {S T R : Scheme.{u}} (d : T ⟶ S) (b : R ⟶ T) (u : R ⟶ S) (e : b ≫ d = u)
    (Z : Over S)

/-- The restriction of a section to a test over the changed base. -/
def restrictValue (r : 𝟙_ _ ⟶ (Over.pullback d).obj Z) (W : Over R) :
    (Over.map u).obj W ⟶ Z :=
  leg d b u e W ≫ point d Z _ (toUnit _ ≫ r)

lemma restrictValue_natural (r : 𝟙_ _ ⟶ (Over.pullback d).obj Z)
    {W W' : Over R} (t : W ⟶ W') :
    restrictValue d b u e Z r W = (Over.map u).map t ≫ restrictValue d b u e Z r W' := by
  unfold restrictValue
  rw [← Category.assoc, ← leg_natural, Category.assoc]
  congr 1
  unfold point
  rw [← (Over.mapPullbackAdj d).homEquiv_naturality_left_symm, ← Category.assoc, comp_toUnit]

lemma restrictValue_point (r : 𝟙_ _ ⟶ (Over.pullback d).obj Z) (W : Over R) :
    point b ((Over.pullback d).obj Z) W ((point u Z W).symm (restrictValue d b u e Z r W) ≫
      (QuotientObject.targetComparison Z d b u e).inv) = toUnit _ ≫ r := by
  apply (point b ((Over.pullback d).obj Z) W).eq_symm_apply.mp
  apply (cancel_mono (QuotientObject.targetComparison Z d b u e).hom).mp
  rw [Category.assoc, Iso.inv_hom_id, Category.comp_id, Equiv.symm_apply_eq, leg_field,
    Equiv.apply_symm_apply]
  rfl

lemma comparison_inv_smul (G : GroupScheme S) [ModObj G.X Z] {W : Over R}
    (g : W ⟶ ((baseChange b).obj ((baseChange d).obj G)).X)
    (y : W ⟶ (Over.pullback u).obj Z) :
    ((g ≫ (Descent.pullbackComparison d b u e G).hom.hom.hom) • y) ≫
      (QuotientObject.targetComparison Z d b u e).inv =
      g • (y ≫ (QuotientObject.targetComparison Z d b u e).inv) := by
  have h := QuotientObject.targetComparison_smul G Z d b u e W
    (g ≫ (Descent.pullbackComparison d b u e G).hom.hom.hom)
    (y ≫ (QuotientObject.targetComparison Z d b u e).inv)
  have hg : (Descent.pullbackComparison d b u e G).hom.hom.hom ≫
      (Descent.pullbackComparison d b u e G).inv.hom.hom = 𝟙 _ :=
    ((Grp.forget _).mapIso (Descent.pullbackComparison d b u e G)).hom_inv_id
  rw [Category.assoc g, hg, Category.comp_id, Category.assoc y, Iso.inv_hom_id,
    Category.comp_id] at h
  rw [← cancel_mono (QuotientObject.targetComparison Z d b u e).hom, Category.assoc,
    Iso.inv_hom_id, Category.comp_id]
  exact h.symm

end Comparison

variable {k : CommRingCat.{u}} {A : CommAlgCat.{u} k}
    {B : Scheme.{u}} {X S : Over B} {V C : Over X.left}
    {G : GroupScheme X.left} [b : ModObj G.X V] {J : CommGroupScheme C.left}
    {χ : V ⟶ C} {h : HiggsPair.Invariant G χ} {a : Parameter X C S}
    (E : StabilizerEvaluation (G := G) b χ J.toGrp) (P : HiggsFiber X a χ h)
    {d : Spec (CommRingCat.of (PowerSeries k)) ⟶ (family X S).left}
    {u : (discSpec A).left ⟶ (family X S).left} (e : (discSpec A).hom ≫ d = u)
    (r : 𝟙_ _ ⟶ (Over.pullback d).obj (fieldSpace a χ h)) (O : V.left.Opens)
    {U : Over (family X S).left} (i : Over.mk ((puncture A).left ≫ u) ⟶ U)

local notation "Z₀" => fieldSpace a χ h
local notation "G₀" => familyGroup X G S
local notation "J₀" => CommGroupScheme.toGrp (centralizer X J a)
local notation "j₀" => inclusion A u
local notation "σ" => Over.hom (discSpec A)
local notation "θ₀" => SpringerDatum.CentralizerFamily.hom (fixedCentralizer E r O)

variable (p : Over.mk i.left ⟶ ((restrictFixed U.hom a h).obj P).P.X)
    (hp : restrictValue d (discSpec A).hom u e (fieldSpace a χ h) r (Over.mk (puncture A).left) =
      P.referencePoint i (inclusion A u) p ≫ P.liftField)

include hp in
/-- The two canonical group comparisons give coordinates whenever the reference
field agrees on the puncture. -/
def fixedCoordinates : Coordinates E P i θ₀ where
  e := (Descent.pullbackComparison d σ u e J₀).symm
  d := (Descent.pullbackComparison d σ u e G₀).symm
  p := p
  evaluation {T} z t := by
    refine reference_evaluation E P e r O _ ?_ z
    rw [Category.assoc, ← hp]
    exact restrictValue_natural d σ u e Z₀ r t

local notation "c₀" => fixedCoordinates E P e r O i p hp
local notation "D₀" => fixedDatum r O
local notation "b₀" => QuotientObject.targetComparison Z₀ d σ u e

/-- In the fixed model the comparison of fields is an isomorphism. -/
def fixedFields : (c₀).Fields D₀ where
  map := (b₀).inv
  equivariant g y := comparison_inv_smul d σ u e Z₀ G₀ g y
  reference := by
    change point σ ((Over.pullback d).obj Z₀) (Over.mk (puncture A).left) ((point u Z₀ _).symm
      (changeLeg i j₀ ≫ point U.hom Z₀ _ (p ≫ (Over.pullback U.hom).map P.liftField)) ≫
        (b₀).inv) = toUnit _ ≫ r
    rw [point_map, ← Category.assoc]
    change point σ ((Over.pullback d).obj Z₀) (Over.mk (puncture A).left) ((point u Z₀ _).symm
      (P.referencePoint i j₀ p ≫ P.liftField) ≫ (b₀).inv) = _
    rw [← hp]
    exact restrictValue_point d σ u e Z₀ r (Over.mk (puncture A).left)

/-- Fixing the characteristic before restriction leaves the entire local field
space as the fibre of the terminal invariant. -/
theorem fixedInvariantFibre : (fixedFields E P e r O i p hp).InvariantFibre (toUnit _) where
  mono := by
    change Mono (b₀).inv
    constructor
    intro W x y hxy
    have hh := congrArg (· ≫ (b₀).hom) hxy
    rwa [Category.assoc, Category.assoc, Iso.inv_hom_id, Category.comp_id, Category.comp_id] at hh
  invariant _ _ := Subsingleton.elim _ _
  range z := by
    refine ⟨fun _ => ⟨z ≫ (b₀).hom, ?_⟩, fun _ => Subsingleton.elim _ _⟩
    change (z ≫ (b₀).hom) ≫ (b₀).inv = z
    rw [Category.assoc, Iso.hom_inv_id, Category.comp_id]

end Langlands.Ngo.Hitchin.DiscLoop

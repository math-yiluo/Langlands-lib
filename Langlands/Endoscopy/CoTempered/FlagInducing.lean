import Langlands.Endoscopy.CoTempered.FlagReflection
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # One inducing representation on the three flag models -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj NNReal ENNReal
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology
open Langlands.HarishChandraSchwartz Langlands.HarishChandraSchwartz.RationalSemistandard
namespace Langlands.Endoscopy.CoTempered.MainDiagram.Mixed
open GenericIntertwining Plancherel Aubert.General Induction Plancherel.StandardIntertwining

universe u
set_option quotPrecheck false
set_option synthInstance.maxHeartbeats 100000
set_option maxRecDepth 4096
set_option maxHeartbeats 2400000
set_option backward.isDefEq.respectTransparency.types false

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace rationalInducedSecondCountable
  rationalInducedT2 rationalInducedNonarchimedean

universe v
variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [Smooth G.X.hom]
  {b : ℕ+} {k N : ℕ}
  {labels : Fin N → Coordinate b k} {s t : Fin N → ℤ}
  {ρ : MatrixRepresentation G (Fin N)}

open BlockOrders
universe w

open Reversal
variable {A : CommGroupScheme (Spec (CommRingCat.of F))}
  {M : GroupScheme (Spec (CommRingCat.of F))} {a : A.toGrp ⟶ M} {j : M ⟶ G}

namespace FlagSeries
attribute [local instance] affine finiteType
variable (X Y : FlagSeries.{u,v} G b k) (C : FlagCompact G)

/-- In the coordinates of the rational Levi, the inverse map used on
inducing representations is precisely the inverse algebraic lift. -/
theorem lift_symm (g : rationalPoints G) (i : X.M ≅ Y.M)
    (hi : i.hom ≫ Y.l ≫ Y.p = (X.l ≫ X.p) ≫ (G.innerIso g).hom)
    (m : parabolicLeviPointSubgroup Y.p Y.l) :
    (parabolicLeviPointHomeomorph X.r).symm ((X.lift Y C g i hi).levi.symm m) =
      rationalPoints.map i.inv ((parabolicLeviPointHomeomorph Y.r).symm m) := by
  let w := X.lift Y C g i hi
  have h : (parabolicLeviPointHomeomorph Y.r).symm (w.levi (w.levi.symm m)) =
      rationalPoints.map i.hom ((parabolicLeviPointHomeomorph X.r).symm (w.levi.symm m)) :=
    Valuations.pointLift_levi X.r Y.r
      (FlagCompact.split X.r X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
      (FlagCompact.radical_closed X.r X.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
      (FlagCompact.split Y.r Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
      (FlagCompact.radical_closed Y.r Y.r.leviSubgroup_isGeometricUnipotentRadical_radicalHom)
      g i hi (w.levi.symm m)
  rw [ContinuousMulEquiv.apply_symm_apply] at h
  rw [h]
  generalize hx : (parabolicLeviPointHomeomorph X.r).symm (w.levi.symm m) = x
  simp only [rationalPoints.map_apply, Category.assoc]
  change x = x ≫ (i.hom ≫ i.inv).hom.hom
  rw [i.hom_inv_id]
  exact (Category.comp_id _).symm

end FlagSeries

namespace FlagTorus
attribute [local instance] FlagSeries.affine
variable [IsAffine M.X.left]
  (B : FlagTorus a j labels ρ) (hG : IsConnectedReductive G) [Mono ρ.hom.hom]
  (R : FlagRanks labels s) (S : FlagRanks labels t)
  (δ : Index b k → rationalCharacters M) (π : SmoothRep.{0,u,v} ℂ (rationalPoints M))
  (C : FlagCompact G)

def inducing : FlagSeries.{u,v} G b k :=
  B.node hG R δ (SmoothRep.pullback (parabolicLeviPointHomeomorph (B.presentation hG R)).symm π)

local notation "X₀" => B.inducing hG R δ π
local notation "Y₀" => B.inducing hG S δ π
local notation "p₀" => parabolicLeviPointHomeomorph (B.presentation hG R)
local notation "p₁" => parabolicLeviPointHomeomorph (B.presentation hG S)

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem admissible (h : π.IsAdmissible) : (X₀).π.IsAdmissible :=
  isAdmissible_comp_continuousMulEquiv π.representation (p₀).symm h

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem finiteLength (h : π.HasFiniteLength) : (X₀).π.HasFiniteLength :=
  SmoothRep.pullbackFunctor_preservesFiniteLength (p₀).symm π h

omit [ValuativeRel F] [IsNonarchimedeanLocalField F] [Smooth G.X.hom] in
theorem unit_comp :
    (Iso.refl M).hom ≫ (Y₀).l ≫ (Y₀).p = ((X₀).l ≫ (X₀).p) ≫ (G.innerIso 1).hom := by
  rw [G.innerIso_one_hom, Category.comp_id, Iso.refl_hom, Category.id_comp]
  exact (B.common hG R S).symm

local notation "h₀" => B.unit_comp hG R S δ π

theorem unit_coordinates (m : parabolicLeviPointSubgroup (Y₀).p (Y₀).l) :
    (p₀).symm (((X₀).lift (Y₀) C 1 (Iso.refl M) h₀).levi.symm m) = (p₁).symm m := by
  have h := FlagSeries.lift_symm (X₀) (Y₀) C 1 (Iso.refl M) h₀ m
  refine h.trans ?_
  rw [rationalPoints.map_apply]
  exact Category.comp_id ((p₁).symm m)

/-- Reordering flags never changes the vector in the common inducing space. -/
def vertical : (X₀).Move (Y₀) C where
  g := 1
  i := Iso.refl M
  hi := h₀
  hδ i := by
    change characterRestrict (𝟙 M) (δ i) = δ i
    rw [characterRestrict_id, AddMonoidHom.id_apply]
  E := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ π) ?_
    intro m
    ext v
    change π.representation ((p₀).symm (((X₀).lift (Y₀) C 1 (Iso.refl M) h₀).levi.symm m)) v =
      π.representation ((p₁).symm m) v
    rw [unit_coordinates]

variable (g : rationalPoints G) (i : M ≅ M) (hi : i.hom ≫ j = j ≫ (G.innerIso g).hom)

def reflection (hi : i.hom ≫ j = j ≫ (G.innerIso g).hom) : (X₀).Reflection where
  g := g
  i := i
  hi := by
    change i.hom ≫ (B.model hG R).l ≫ (B.model hG R).p =
      ((B.model hG R).l ≫ (B.model hG R).p) ≫ (G.innerIso g).hom
    rw [(B.model hG R).comp]
    exact hi

local notation "r₀" => B.reflection hG R δ π g i hi
local notation "r₁" => B.reflection hG S δ π g i hi
local notation "wX" => (r₀).target C
local notation "wY" => (r₁).target C

/-- The same vertical move on the translated inducing representation. -/
def translatedVertical : (wX).Move (wY) C where
  g := 1
  i := Iso.refl M
  hi := h₀
  hδ d := by
    change characterRestrict (𝟙 M) (characterRestrict i.inv (δ d)) = _
    rw [characterRestrict_id, AddMonoidHom.id_apply]
    rfl
  E := by
    refine Representation.Equiv.mk (LinearEquiv.refl ℂ π) ?_
    intro m
    let n := ((X₀).lift (Y₀) C 1 (Iso.refl M) h₀).levi.symm m
    have h₁ := FlagSeries.lift_symm (X₀) (X₀) C g i (r₀).hi n
    have h₂ := FlagSeries.lift_symm (Y₀) (Y₀) C g i (r₁).hi m
    have hn : (parabolicLeviPointHomeomorph (X₀).r).symm n =
        (parabolicLeviPointHomeomorph (Y₀).r).symm m := B.unit_coordinates hG R S δ π C m
    ext v
    change π.representation ((parabolicLeviPointHomeomorph (X₀).r).symm
        (((X₀).lift (X₀) C g i (r₀).hi).levi.symm n)) v =
      π.representation ((parabolicLeviPointHomeomorph (Y₀).r).symm
        (((Y₀).lift (Y₀) C g i (r₁).hi).levi.symm m)) v
    rw [h₁, h₂, hn]
    rfl

theorem vertical_apply (x : Parameters b k) (v : π) :
    (B.vertical hG R S δ π C).change.identify x v = v := rfl

theorem translatedVertical_apply (x : Parameters b k) (v : π) :
    (B.translatedVertical hG R S δ π C g i hi).change.identify x v = v := rfl

theorem reflection_apply (x : Parameters b k) (v : π) :
    ((r₀).move C).change.identify x v = v := rfl

/-- Equality of the actual products of representatives, before any
passage to Weyl group classes. -/
theorem representatives :
    ((r₁).move C).change.w.rep * (B.vertical hG R S δ π C).change.w.rep =
      (B.translatedVertical hG R S δ π C g i hi).change.w.rep * ((r₀).move C).change.w.rep := by
  change g * 1 = 1 * g
  rw [mul_one, one_mul]

end FlagTorus
end Langlands.Endoscopy.CoTempered.MainDiagram.Mixed

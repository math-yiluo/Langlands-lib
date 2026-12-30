import Langlands.Endoscopy.Weighted.FacetPairedTorus
import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof
import Langlands.GroupScheme.Torus.FiniteMatrixRowWeightCocharacter
import Langlands.Endoscopy.Weighted.FacetTransporterMulProof

/-! # Extracting the torus part of a matched reflection lift -/

noncomputable section

universe i x y r u u'

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.GroupScheme.RankOneRootCellRelation (cu cu_neg charValue_eq_cu)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1600000
set_option maxRecDepth 12000
set_option synthInstance.maxHeartbeats 150000

section RankOne

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (a : p.rootIndex) {x y : Ga k ⟶ G}
  (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root a))
  (hy : VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root a))
  (hr : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot a) x y Z)

/-- Coroot point before inclusion into the ambient group. -/
def corootUnit (v : kˣ) : Lie.AffinePoints p.torus.toGrp k :=
  (Gm.affineUnitsEquiv (CommRingCat.of k) (CommAlgCat.of k k)).symm v ≫
    (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom

theorem characterValue_corootUnit (χ : characterLattice p.torus) (v : kˣ) :
    Lie.characterValue χ (corootUnit p a v) =
      v ^ p.rootDatum.toLinearMap χ (p.rootDatum.coroot a) := by
  rw [corootUnit, Lie.characterValue_cocharacter, MulEquiv.apply_symm_apply, ← p.isRootDatum.1]

include hx hr in
private theorem scaledWordAt (Z : Over (Spec (CommRingCat.of k))) (v : Γ(Z.left, ⊤)ˣ) :
    rootPoint x Z v.val * rootPoint y Z (-(v⁻¹).val) * rootPoint x Z v.val =
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
        (rootPoint x Z 1 * rootPoint y Z (-1) * rootPoint x Z 1) := by
  refine rankOne_scaled_word (rootPoint x Z) (rootPoint y Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a)) (rootPoint_add _ _)
    (rootPoint_add _ _) ?_ v ?_
  · intro b c u hu
    let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
    have h (d : Γ(Z.left, ⊤)) : RootCell.crd (q d) = d := by
      rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
    exact hr Z (q b) (q c) (q ((u⁻¹).val * b)) (q ((u⁻¹).val * c)) u
      (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])
  · have h₂ : latticePairing p.torus (p.rootDatum.root a) (p.rootDatum.coroot a) = 2 := by
      rw [← p.isRootDatum.1]
      exact p.rootDatum.root_coroot_two a
    have h := hx Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (v⁻¹).val
    rw [charValue_eq_cu, cu_cocharacterAt, h₂, zpow_two,
      ← Units.val_mul, mul_inv_cancel_right] at h
    simp only [Category.assoc] at h
    rw [cocharacterPointAt_apply]
    exact h

include hx hr in
private theorem scaledWord (v : kˣ) :
    simpleRootPoint x v.val * simpleRootPoint y (-(v⁻¹).val) * simpleRootPoint x v.val =
      (corootUnit p a v ≫ p.inclusion.hom.hom) *
        (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) := by
  let Z := (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))
  let f := (Scheme.ΓSpecIso (CommRingCat.of k)).inv.hom
  have h := scaledWordAt p a hx hr Z (Units.map f.toMonoidHom v)
  rw [← map_inv (Units.map f.toMonoidHom) v] at h
  simp only [simpleRootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg, map_one,
    corootUnit, Category.assoc]
  exact h

/-- The correction for both the trailing torus point and the change of scale. -/
def adjustUnit (v : kˣ) (t : Lie.AffinePoints p.torus.toGrp k) :=
  (corootUnit p a (Lie.characterValue (p.rootDatum.root a) t))⁻¹ * t * (corootUnit p a v)⁻¹

include hx hy hr in
theorem move_past_lift (v : kˣ) (t : Lie.AffinePoints p.torus.toGrp k) :
    (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) *
      (t ≫ p.inclusion.hom.hom) = (adjustUnit p a v t ≫ p.inclusion.hom.hom) *
      (simpleRootPoint x v.val * simpleRootPoint y (-(v⁻¹).val) * simpleRootPoint x v.val) := by
  let z := Lie.characterValue (p.rootDatum.root a) t
  let n := simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1
  let b := t ≫ p.inclusion.hom.hom
  have e : Lie.characterValue (-p.rootDatum.root a) t = z⁻¹ := by
    have hn : t ≫ (CommGroupScheme.groupHom (-p.rootDatum.root a)).hom.hom =
        (t ≫ (CommGroupScheme.groupHom (p.rootDatum.root a)).hom.hom)⁻¹ :=
      congrArg Additive.toMul ((evalPoint t).map_neg _)
    rw [Lie.characterValue, hn, map_inv]; rfl
  have h : b * n * b⁻¹ = (corootUnit p a z ≫ p.inclusion.hom.hom) * n := by
    refine Eq.trans ?_ (scaledWord p a hx hr z)
    have hp := hx.affinePoint_conjugation (CommAlgCat.of k k) t 1
    have hm := hy.affinePoint_conjugation (CommAlgCat.of k k) t (-1)
    rw [mul_one] at hp
    rw [e, mul_neg_one] at hm
    unfold b n simpleRootPoint z
    unfold z at hm
    rw [← hm, ← hp]
    group
  rw [scaledWord p a hx hr v, adjustUnit, MonObj.mul_comp, MonObj.mul_comp,
    GrpObj.inv_comp, GrpObj.inv_comp]
  change n * b = (corootUnit p a z ≫ p.inclusion.hom.hom)⁻¹ * b *
    (corootUnit p a v ≫ p.inclusion.hom.hom)⁻¹ * ((corootUnit p a v ≫ p.inclusion.hom.hom) * n)
  rw [mul_assoc _ _ (_ * n), inv_mul_cancel_left, mul_assoc _ b n]
  rw [mul_inv_eq_iff_eq_mul] at h
  rw [h, mul_assoc _ n b, inv_mul_cancel_left]

end RankOne

open Nonstandard
open scoped GeometricLie

namespace Chart

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
  {L : Type u'} [Field L] [ValuativeRel L] [TopologicalSpace L] [IsNonarchimedeanLocalField L]
  {A' : FieldFrame k L} {B' : TameFrame A'} {Q : TameGrading B'}
  {C : Chart R P} {E : Chart R Q}

local notation "K" => SeparableClosure F
local notation "K'" => SeparableClosure L

attribute [local instance] affineBaseChange

private local instance : IsAffineHom (Ga K).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of K) 1

/-- The pinning coordinates are followed by conjugation by the chart element. -/
def pinningToChart (C : Chart R P) :
    Lie.AffinePoints (Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) C.G) K ≃*
      GeometricLie.Points K C.G :=
  (Lie.affineBaseChangeEquiv F K C.G K).trans (MulAut.conj C.g)

/-- The normalized word has the chart tangent as its positive tangent. -/
def IsScaledLift (C : Chart R P) (a : R) (n : GeometricLie.Points K C.G) : Prop :=
  let p := C.p.toSplitPinning
  let j := C.L.index.symm a
  ∃ (x y : Ga K ⟶ Functor.obj (GroupScheme.baseChange (algebraBaseMap F K)) C.G) (v : Kˣ),
    VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j) ∧
    VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root j) ∧
    (∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z) ∧
    (v : K) • Lie.targetMapLinear x K (gaEpsilon K) = C.raw a ∧
    n = C.pinningToChart
      (simpleRootPoint x v.val * simpleRootPoint y (-(v⁻¹).val) * simpleRootPoint x v.val)

/-- Moving the torus point to the left simultaneously replaces a lift by its
normalized word. -/
theorem IsRootLift.factor {a : R} {v : Kˣ} {n : GeometricLie.Points K C.G}
    (h : C.IsRootLift a v n) (t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    ∃ m, C.IsScaledLift a m ∧
      n * C.point t = C.point (adjustUnit C.p.toSplitPinning (C.L.index.symm a) v t) * m := by
  obtain ⟨x, y, hx, hy, hr, he, rfl⟩ := h
  refine ⟨_, ⟨x, y, v, hx, hy, hr, he, rfl⟩, ?_⟩
  have e := congrArg C.pinningToChart
    (move_past_lift C.p.toSplitPinning (C.L.index.symm a) hx hy hr v t)
  rw [map_mul C.pinningToChart (_ * _) (_ ≫ _),
    map_mul C.pinningToChart (_ ≫ _) (_ * _)] at e
  exact e

theorem matched_corootUnit (C : Chart R P) (E : Chart R Q) (a : R)
    {v : Kˣ} {v' : K'ˣ} (h : MatchedUnit P Q v v') :
    C.MatchedTorus E (corootUnit C.p.toSplitPinning (C.L.index.symm a) v)
      (corootUnit E.p.toSplitPinning (E.L.index.symm a) v') := by
  intro χ
  rw [characterValue_corootUnit, characterValue_corootUnit, C.L.pairing, E.L.pairing,
    Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h.zpow _

theorem MatchedTorus.adjust (a : R) {t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K}
    {t' : Lie.AffinePoints E.p.toSplitPinning.torus.toGrp K'} (h : C.MatchedTorus E t t')
    {v : Kˣ} {v' : K'ˣ} (hv : MatchedUnit P Q v v') :
    C.MatchedTorus E (adjustUnit C.p.toSplitPinning (C.L.index.symm a) v t)
      (adjustUnit E.p.toSplitPinning (E.L.index.symm a) v' t') := by
  unfold adjustUnit
  refine MatchedTorus.mul (MatchedTorus.mul (MatchedTorus.inv ?_) h)
    (matched_corootUnit C E a hv).inv
  apply matched_corootUnit C E a
  rw [← C.L.root, ← E.L.root, Equiv.apply_symm_apply, Equiv.apply_symm_apply]
  exact h _

end Chart
end Langlands.Endoscopy.Weighted.Facet

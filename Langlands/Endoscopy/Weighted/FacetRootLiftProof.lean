import Langlands.Endoscopy.Weighted.FacetTransporter
import Langlands.Endoscopy.Weighted.FacetPinnedWeightProof

/-! # Root lifts of a chart reflect the embedded torus -/

noncomputable section

universe i x y r u

open CategoryTheory AlgebraicGeometry Opposite Langlands.GroupScheme Langlands.Ngo
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.GroupScheme.RankOneRootCellRelation (cu cu_neg charValue_eq_cu)
open scoped CategoryTheory.MonObj

namespace Langlands.Endoscopy.Weighted.Facet

set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1400000
set_option maxRecDepth 12000

section RootTriple

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] (p : SplitPinning G) (j : p.rootIndex) (x y : Ga k ⟶ G)

/-- A root pairs with its coroot to `2`. -/
theorem rootIndex_pairing_two :
    latticePairing p.torus (p.rootDatum.root j) (p.rootDatum.coroot j) = 2 := by
  rw [← p.isRootDatum.1]
  exact p.rootDatum.root_coroot_two j

/-- The reflection of a root acts on characters by precomposition with
`𝟙 - root ≫ coroot`. -/
theorem rootIndex_reflection_eq_comp (ψ : characterLattice p.torus) :
    p.rootDatum.reflection j ψ =
      (𝟙 p.torus - p.rootDatum.root j ≫ p.rootDatum.coroot j) ≫ ψ := by
  change p.rootDatum.reflection j ψ = characterAut (latticeReflectionIso (p.rootDatum.root j)
    (p.rootDatum.coroot j) (rootIndex_pairing_two p j)) ψ
  rw [characterAut_latticeReflectionIso, ← p.isRootDatum.1, RootPairing.reflection_apply]
  rfl

variable {p j x y}

/-- For root maps of a root and its negative satisfying the rank-one relation,
`x(v) y(-v⁻¹) x(v)` is the coroot at `v` times `x(1) y(-1) x(1)`. -/
theorem rootTriple_scale
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z)
    (Z : Over (Spec (CommRingCat.of k))) (v : Γ(Z.left, ⊤)ˣ) :
    rootPoint x Z v.val * rootPoint y Z (-(v⁻¹).val) * rootPoint x Z v.val =
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j) v *
        (rootPoint x Z 1 * rootPoint y Z (-1) * rootPoint x Z 1) := by
  have gauss : ∀ (a b : Γ(Z.left, ⊤)) (w : Γ(Z.left, ⊤)ˣ), w.val = 1 + a * b →
      rootPoint x Z a * rootPoint y Z b =
      rootPoint y Z ((w⁻¹).val * b) *
        cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j) w *
        rootPoint x Z ((w⁻¹).val * a) := by
    intro a b w hw
    let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
    have h (b : Γ(Z.left, ⊤)) : RootCell.crd (q b) = b := by
      rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
    exact hrel Z (q a) (q b) (q ((w⁻¹).val * a)) (q ((w⁻¹).val * b)) w
      (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])
  have hscale : cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j) v *
      rootPoint x Z (v⁻¹).val * (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j) v)⁻¹ =
      rootPoint x Z v.val := by
    have h := hx Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot j)).hom.hom) (v⁻¹).val
    rw [charValue_eq_cu, cu_cocharacterAt, rootIndex_pairing_two, zpow_two,
      ← Units.val_mul, mul_inv_cancel_right] at h
    simp only [Category.assoc] at h
    rw [cocharacterPointAt_apply]
    exact h
  exact rankOne_scaled_word (rootPoint x Z) (rootPoint y Z)
    (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j)) (rootPoint_add _ _)
    (rootPoint_add _ _) gauss v hscale

/-- Conjugation by `x(1) y(-1) x(1)`, for root maps `x, y` of a root and its
negative satisfying the rank-one relation, acts on torus points through
`𝟙 - root ≫ coroot`. -/
theorem rootTriple_conjugates
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (hy : VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root j))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z)
    (Z : Over (Spec (CommRingCat.of k))) (t : Z ⟶ p.torus.X) :
    let n := rootPoint x Z 1 * rootPoint y Z (-1) * rootPoint x Z 1
    n * (t ≫ p.inclusion.hom.hom) * n⁻¹ =
      (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root j ≫
        p.rootDatum.coroot j)).hom.hom) ≫ p.inclusion.hom.hom := by
  intro n
  let v := cu (p.rootDatum.root j) t
  let d := cocharacterPointAt Z p.inclusion (p.rootDatum.coroot j) v
  let xt := t ≫ p.inclusion.hom.hom
  have ht : xt * n * xt⁻¹ = d * n := by
    refine Eq.trans ?_ (rootTriple_scale hx hrel Z v)
    have hp := hx Z t 1
    have hm := hy Z t (-1)
    rw [charValue_eq_cu, mul_one] at hp
    rw [charValue_eq_cu, cu_neg, mul_neg_one] at hm
    unfold n xt
    unfold rootPoint v
    rw [← hm, ← hp]
    group
  have he : (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root j ≫
        p.rootDatum.coroot j)).hom.hom) ≫ p.inclusion.hom.hom = d⁻¹ * xt := by
    have hneg : t ≫ (CommGroupScheme.groupHom
        (-(p.rootDatum.root j ≫ p.rootDatum.coroot j))).hom.hom =
        (t ≫ (CommGroupScheme.groupHom
          (p.rootDatum.root j ≫ p.rootDatum.coroot j)).hom.hom)⁻¹ :=
      congrArg Additive.toMul ((evalPoint t).map_neg _)
    rw [sub_eq_neg_add, comp_groupHom_add, hneg, comp_groupHom_comp,
      show (CommGroupScheme.groupHom (𝟙 p.torus)).hom.hom = 𝟙 p.torus.X from rfl,
      Category.comp_id, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
    unfold d v cu xt
    rw [cocharacterPointAt_apply, MulEquiv.symm_apply_apply]
  rw [he]
  change n * xt * n⁻¹ = d⁻¹ * xt
  rw [mul_inv_eq_iff_eq_mul] at ht
  rw [mul_inv_eq_iff_eq_mul, mul_assoc d⁻¹, ht, ← mul_assoc, inv_mul_cancel_left]

/-- The rational-point form of `rootTriple_conjugates`. -/
theorem simpleRootTriple_conjugates
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (hy : VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root j))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z)
    (t : Lie.AffinePoints p.torus.toGrp k) :
    (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) *
        (t ≫ p.inclusion.hom.hom) *
        (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1)⁻¹ =
      (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root j ≫
        p.rootDatum.coroot j)).hom.hom) ≫ p.inclusion.hom.hom := by
  have h : simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1 =
      rootPoint x ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) 1 *
      rootPoint y ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) (-1) *
      rootPoint x ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) 1 := by
    simp only [simpleRootPoint, rootPoint, VectorGroup.affinePoint_eq_scalarPoint, map_neg,
      map_one]
  rw [h]
  exact rootTriple_conjugates hx hy hrel _ t

end RootTriple

/-- A root lift of a chart conjugates the embedded torus through the
reflection of its root. -/
theorem rootLiftReflection :
  ∀ {D : Nonstandard.BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) (a : R) (c : (SeparableClosure F)ˣ)
    (n : GeometricLie.Points (SeparableClosure F) C.G), C.IsRootLift a c n →
  ∀ t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F),
    ∃ t' : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F),
      n * C.point t * n⁻¹ = C.point t' ∧
      ∀ χ : D.X, Lie.characterValue (C.L.weight χ) t' =
        Lie.characterValue (C.L.weight (D.datum.reflection a χ)) t := by
  intro D R k _ _ F _ _ _ _ A B P C a c n hn t
  obtain ⟨x, y, hx, hy, hrel, -, hn⟩ := hn
  refine ⟨t ≫ (CommGroupScheme.groupHom (𝟙 C.p.toSplitPinning.torus -
      C.p.toSplitPinning.rootDatum.root (C.L.index.symm a) ≫
        C.p.toSplitPinning.rootDatum.coroot (C.L.index.symm a))).hom.hom, ?_, fun χ => ?_⟩
  · have h := simpleRootTriple_conjugates hx hy hrel t
    rw [hn]
    unfold Chart.point
    rw [← h]
    simp only [map_mul, map_inv]
    group
  · rw [← Lie.characterValue_comp, ← rootIndex_reflection_eq_comp, ← C.L.reflection,
      LeviCoordinates.conjugate_apply, Equiv.apply_symm_apply]

end Langlands.Endoscopy.Weighted.Facet

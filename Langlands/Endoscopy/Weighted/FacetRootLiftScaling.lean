import Langlands.Endoscopy.Weighted.FacetRootLiftProof
import Langlands.Endoscopy.Weighted.FacetWordIntegrality
import Langlands.Endoscopy.Weighted.FacetHyperspecialIntegralLift
import Langlands.GroupScheme.Rational.LinkedRootOppositePairs
import Langlands.GroupScheme.Rational.RootFactorPairConsequences
import Langlands.GroupScheme.Rational.GenericTorusCocharacter
import Langlands.GroupScheme.Reductive.LocalWeylNormalizationField
import Langlands.GroupScheme.Reductive.SplitPinnedOppositeFactorPairs
import Langlands.GroupScheme.Reductive.SplitBigCellField
import Langlands.GroupScheme.Reductive.AffineRootLieDerivative
import Langlands.LocalField.ValuativeInfinite

/-! # Two root lifts of one root differ by a coroot value -/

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

section Partner

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {j : p.rootIndex}

open scoped MonoidalCategory

local notation "pt" => 𝟙_ (Over (Spec (CommRingCat.of k)))

/-- The negative line of a linked parametrization is the only rescaling of itself that
satisfies the rank-one relation with the positive line on the base. -/
theorem linkedScale_eq_one
    (W : LinkedRootParametrization p.inclusion (p.rootDatum.root j) (p.rootDatum.coroot j))
    (hk : ∃ e : k, e ≠ 0 ∧ 1 + e ≠ 0) {s : k}
    (hrel : RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) W.positive
      (scaleHom s ≫ W.negative) pt) : s = 1 := by
  have : Mono p.inclusion.hom.hom.left := p.isMaximalTorus.2.1.mono
  have hα : p.rootDatum.root j ≠ 0 := (p.root_mem_relativeRoots j).1
  obtain ⟨e, he, he1⟩ := hk
  have hs : s ≠ 0 := ne_zero_of_relationOver hα W.positive_represents hrel he he1
  have hvr := isRepresentedBy_scaleHom_comp W.negative_represents hs
  have hve := isTorusEquivariant_scaleHom W.negative_equivariant s
  have hx1 : rootPoint W.positive pt 1 ≠ 1 := by
    have e1 : rootPoint W.positive pt 1 = W.xpPoint 1 := by
      rw [xpPoint, map_one]
      rfl
    rw [e1]
    exact W.xpPoint_ne_one one_ne_zero
  have hmem : rootPoint W.positive pt 1 ∈
      (RelativeRoot.subgroup p.inclusion (p.rootDatum.root j)).carrier pt := by
    rw [← W.positive_represents.2]
    exact ⟨_, rfl⟩
  have h1 := isOppositeFactorPair_weylPoint p.isSplitTorus hα W.positive_represents hvr hve hrel
    (p.root_mem_relativeRoots j) (splitPinnedOppositeFactorPairs k G p) hx1
  have h2 := isOppositeFactorPair_weylPoint p.isSplitTorus hα W.positive_represents
    W.negative_represents W.negative_equivariant (W.relation _)
    (p.root_mem_relativeRoots j) (splitPinnedOppositeFactorPairs k G p) hx1
  have heq := congrArg Prod.fst (h1.eq p.inclusion p.isSplitTorus hα hmem hx1 h2)
  simp only [rootPoint_scaleHom] at heq
  have h4 := SplitBigCell.rootPoint_injective W.negative_represents pt heq
  apply baseScalar_pt_injective (E := k)
  rw [map_one]
  linear_combination -h4

/-- Rescalings `l • x₊`, `m • x₋` of a linked parametrization satisfying the rank-one
relation, with `l ≠ 0`, have inverse scalars. -/
theorem linkedScale_mul_eq_one
    (W : LinkedRootParametrization p.inclusion (p.rootDatum.root j) (p.rootDatum.coroot j))
    (hk : ∃ e : k, e ≠ 0 ∧ 1 + e ≠ 0) {l m : k} (hl : l ≠ 0)
    (hrel : RootCell.RelationOver p.inclusion (p.rootDatum.coroot j)
      (scaleHom l ≫ W.positive) (scaleHom m ≫ W.negative) pt) : l * m = 1 :=
  linkedScale_eq_one W hk (relationOver_scaleHom hl hrel)

end Partner

section Simple

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}

set_option quotPrecheck false in
local notation "Zk" => (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))

/-- On the affine test scheme of the field itself, base scalars are the global sections. -/
theorem baseScalar_affineTest (d : k) :
    baseScalar Zk d = (Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))).inv d := by
  change ((Scheme.ΓSpecIso (CommRingCat.of k)).inv ≫
    (Spec.map (CommRingCat.ofHom (algebraMap k (CommAlgCat.of k k)))).appTop).hom d = _
  rw [← Scheme.ΓSpecIso_inv_naturality]
  rfl

theorem simpleRootPoint_eq_rootPoint (v : Ga k ⟶ G) (t : k) :
    simpleRootPoint v t =
      rootPoint v Zk ((Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))).inv t) := by
  unfold simpleRootPoint
  rw [VectorGroup.affinePoint_eq_scalarPoint]
  rfl

theorem simpleRootPoint_scaleHom (v : Ga k ⟶ G) (d t : k) :
    simpleRootPoint (scaleHom d ≫ v) t = simpleRootPoint v (d * t) := by
  rw [simpleRootPoint_eq_rootPoint, simpleRootPoint_eq_rootPoint, rootPoint_scaleHom,
    baseScalar_affineTest, map_mul]

end Simple

section Rescale

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {j : p.rootIndex}

set_option quotPrecheck false in
local notation "Zk" => (algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))

local instance : IsAffineHom (Ga k).X.hom :=
  VectorGroup.isAffineHom_groupScheme (CommRingCat.of k) 1

/-- The unit of the global sections of the affine test scheme of `k` given by a unit
of `k`. -/
def affineUnit (s : kˣ) : Γ((Zk).left, ⊤)ˣ :=
  Units.map (Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))).inv.hom.toMonoidHom s

theorem affineUnit_val (s : kˣ) :
    ((affineUnit s : Γ((Zk).left, ⊤)ˣ) : Γ((Zk).left, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))).inv (s : k) := rfl

theorem affineUnit_inv_val (s : kˣ) :
    (((affineUnit s)⁻¹ : Γ((Zk).left, ⊤)ˣ) : Γ((Zk).left, ⊤)) =
      (Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))).inv ((s⁻¹ : kˣ) : k) := rfl

omit [IsAffineHom G.X.hom] in
/-- A character takes the value `s ^ ⟨χ, ν⟩` at the cocharacter `ν` evaluated at `s`. -/
theorem characterValue_affineUnit {T : CommGroupScheme (Spec (CommRingCat.of k))}
    (χ : characterLattice T) (ν : cocharacterLattice T) (s : kˣ) :
    Lie.characterValue χ ((Gm.pointsEquiv _ Zk).symm (affineUnit s) ≫
      (CommGroupScheme.groupHom ν).hom.hom) = s ^ latticePairing T χ ν := by
  rw [CoordinateWeights.characterValue_cocharacter]
  congr 1
  apply Units.ext
  rw [Gm.affinePointsEquiv_val]
  erw [MulEquiv.apply_symm_apply]
  rw [affineUnit_val]
  exact Iso.inv_hom_id_apply (Scheme.ΓSpecIso (CommRingCat.of (CommAlgCat.of k k))) (s : k)

/-- The rational-point form of `rootTriple_scale`. -/
theorem simpleRootTriple_scale {x y : Ga k ⟶ G}
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z) (s : kˣ) :
    simpleRootPoint x (s : k) * simpleRootPoint y (-((s⁻¹ : kˣ) : k)) *
        simpleRootPoint x (s : k) =
      ((Gm.pointsEquiv _ Zk).symm (affineUnit s) ≫
          (CommGroupScheme.groupHom (p.rootDatum.coroot j)).hom.hom ≫ p.inclusion.hom.hom) *
        (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) := by
  have h := rootTriple_scale hx hrel Zk (affineUnit s)
  rw [cocharacterPointAt_apply, affineUnit_val, affineUnit_inv_val] at h
  simp only [simpleRootPoint_eq_rootPoint, map_neg, map_one]
  exact h

/-- Suppose two pairs of opposite root maps satisfy the rank-one relation and their
positive maps have the same nonzero tangent vector after scaling by `c` and `c'`. Then
the word
`x'(1) y'(-1) x'(1)` is the coroot at `c / c'` times `x(1) y(-1) x(1)`. -/
theorem rootTriple_rescale (hK : ∃ e : k, e ≠ 0 ∧ 1 + e ≠ 0) {x y x' y' : Ga k ⟶ G}
    (hx : VectorGroup.IsTorusEquivariant p.inclusion x (p.rootDatum.root j))
    (hy : VectorGroup.IsTorusEquivariant p.inclusion y (-p.rootDatum.root j))
    (hrel : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x y Z)
    (hx' : VectorGroup.IsTorusEquivariant p.inclusion x' (p.rootDatum.root j))
    (hy' : VectorGroup.IsTorusEquivariant p.inclusion y' (-p.rootDatum.root j))
    (hrel' : ∀ Z, RootCell.RelationOver p.inclusion (p.rootDatum.coroot j) x' y' Z)
    {c c' : kˣ}
    (hc : (c : k) • Lie.targetMapLinear x k (gaEpsilon k) =
      (c' : k) • Lie.targetMapLinear x' k (gaEpsilon k))
    (hne : (c : k) • Lie.targetMapLinear x k (gaEpsilon k) ≠ 0) :
    ∃ t : Lie.AffinePoints p.torus.toGrp k,
      simpleRootPoint x' 1 * simpleRootPoint y' (-1) * simpleRootPoint x' 1 =
        (t ≫ p.inclusion.hom.hom) *
          (simpleRootPoint x 1 * simpleRootPoint y (-1) * simpleRootPoint x 1) ∧
      ∀ χ : characterLattice p.torus, Lie.characterValue χ t =
        (c / c') ^ latticePairing p.torus χ (p.rootDatum.coroot j) := by
  have hα : p.rootDatum.root j ≠ 0 := (p.root_mem_relativeRoots j).1
  let W := p.linkedRootParametrization j
  obtain ⟨l, rfl⟩ :=
    exists_eq_scaleHom_comp_of_factor hα W.positive_represents W.positive_equivariant hx
  obtain ⟨l', rfl⟩ :=
    exists_eq_scaleHom_comp_of_factor hα W.positive_represents W.positive_equivariant hx'
  obtain ⟨m, rfl⟩ := exists_eq_scaleHom_comp_of_factor (neg_ne_zero.mpr hα)
    W.negative_represents W.negative_equivariant hy
  obtain ⟨m', rfl⟩ := exists_eq_scaleHom_comp_of_factor (neg_ne_zero.mpr hα)
    W.negative_represents W.negative_equivariant hy'
  have ht := targetMap_scaleHom_comp_gaEpsilon W.positive l
  have ht' := targetMap_scaleHom_comp_gaEpsilon W.positive l'
  change Lie.targetMapLinear (scaleHom l ≫ W.positive) k (gaEpsilon k) =
    l • Lie.targetMapLinear W.positive k (gaEpsilon k) at ht
  change Lie.targetMapLinear (scaleHom l' ≫ W.positive) k (gaEpsilon k) =
    l' • Lie.targetMapLinear W.positive k (gaEpsilon k) at ht'
  rw [ht, ht', smul_smul, smul_smul] at hc
  rw [ht, smul_smul] at hne
  have hd : Lie.targetMapLinear W.positive k (gaEpsilon k) ≠ 0 := fun h =>
    hne (by rw [h, smul_zero])
  have hl : l ≠ 0 := fun h => hne (by rw [h, mul_zero, zero_smul])
  have hcl : (c : k) * l = c' * l' := smul_left_injective k hd hc
  have hl' : l' ≠ 0 := by
    rintro rfl
    rw [mul_zero] at hcl
    exact hl ((mul_eq_zero.mp hcl).resolve_left c.ne_zero)
  have hlm : l * m = 1 := linkedScale_mul_eq_one W hK hl (hrel _)
  have hlm' : l' * m' = 1 := linkedScale_mul_eq_one W hK hl' (hrel' _)
  have hmc : m' * c = m * c' := by
    linear_combination (m * m') * hcl - (m' * c) * hlm + (m * c') * hlm'
  refine ⟨(Gm.pointsEquiv _ Zk).symm (affineUnit (c / c')) ≫
    (CommGroupScheme.groupHom (p.rootDatum.coroot j)).hom.hom, ?_,
    fun χ => characterValue_affineUnit χ _ _⟩
  have e1 : simpleRootPoint (scaleHom l' ≫ W.positive) 1 =
      simpleRootPoint (scaleHom l ≫ W.positive) ((c / c' : kˣ) : k) := by
    rw [simpleRootPoint_scaleHom, simpleRootPoint_scaleHom]
    congr 1
    rw [Units.val_div_eq_div_val, mul_one, mul_div_assoc', eq_div_iff c'.ne_zero]
    linear_combination -hcl
  have e2 : simpleRootPoint (scaleHom m' ≫ W.negative) (-1) =
      simpleRootPoint (scaleHom m ≫ W.negative) (-(((c / c')⁻¹ : kˣ) : k)) := by
    rw [simpleRootPoint_scaleHom, simpleRootPoint_scaleHom]
    congr 1
    rw [Units.val_inv_eq_inv_val, Units.val_div_eq_div_val, inv_div, mul_neg, mul_neg,
      mul_one, neg_inj, mul_div_assoc', eq_div_iff c.ne_zero]
    exact hmc
  rw [e1, e2, simpleRootTriple_scale hx hrel, Category.assoc]

end Rescale

/-- Two root lifts of one root differ by the coroot at the quotient of their scalars. -/
theorem rootLiftScaling :
  ∀ {D : Nonstandard.BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {A : FieldFrame k F} {B : TameFrame A} {P : TameGrading B}
    (C : Chart R P) (a : R) (c c' : (SeparableClosure F)ˣ)
    (n n' : GeometricLie.Points (SeparableClosure F) C.G),
    C.IsRootLift a c n → C.IsRootLift a c' n' →
    ∃ t : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp (SeparableClosure F),
      n' = C.point t * n ∧
      ∀ χ : D.X, Lie.characterValue (C.L.weight χ) t =
        (c / c') ^ (D.datum.toLinearMap χ (D.datum.coroot a)) := by
  intro D R k _ _ F _ _ _ _ A B P C a c c' n n' hn hn'
  obtain ⟨x, y, hx, hy, hrel, htan, rfl⟩ := hn
  obtain ⟨x', y', hx', hy', hrel', htan', rfl⟩ := hn'
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite (SeparableClosure F) :=
    Infinite.of_injective _ (algebraMap F (SeparableClosure F)).injective
  have hK : ∃ e : SeparableClosure F, e ≠ 0 ∧ 1 + e ≠ 0 := by
    classical
    obtain ⟨e, he⟩ := Infinite.exists_notMem_finset ({0, -1} : Finset (SeparableClosure F))
    refine ⟨e, fun h => he (by simp [h]), fun h => he ?_⟩
    rw [Finset.mem_insert, Finset.mem_singleton]
    right
    linear_combination h
  obtain ⟨t, hword, hchar⟩ := rootTriple_rescale hK hx hy hrel hx' hy' hrel'
    (htan.trans htan'.symm) (htan ▸ C.nonzero a)
  refine ⟨t, ?_, fun χ => ?_⟩
  · rw [hword]
    unfold Chart.point
    simp only [map_mul]
    group
  · rw [hchar, ← C.p.toSplitPinning.isRootDatum.1, C.L.pairing, Equiv.apply_symm_apply]

end Langlands.Endoscopy.Weighted.Facet

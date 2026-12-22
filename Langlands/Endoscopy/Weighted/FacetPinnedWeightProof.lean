import Langlands.Endoscopy.Weighted.FacetInitial
import Langlands.Endoscopy.Weighted.FacetCharacter
import Langlands.Endoscopy.Weighted.KostantCorrectionTransport
import Langlands.GroupScheme.Torus.EquivariantCharacterValueDescent
import Langlands.LocalField.ValuativeInfinite

/-! # The weight formula for a realized pinned expansion

This module proves `PinnedWeightStatement`. Conjugation by the simple lift
`A(1) B(-1) A(1)` of a simple root acts on torus points through the
endomorphism `𝟙 - root ≫ coroot`, by the rank-one relation of
`KostantRootMaps` alone; a product of simple lifts then acts through the
inverse of its Weyl word on characters. Galois descent of the embedded torus
points and separation of characters by points give the weight formula. -/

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

section Algebra

variable {R H : Type*} [CommRing R] [Group H] (A B : R → H) (D : Rˣ → H)

/-- For two additive one-parameter maps into a group satisfying the rank-one
relation, the word `A v · B (-v⁻¹) · A v` is `D v` times `A 1 · B (-1) · A 1`. -/
theorem rankOne_scaled_word (addA : ∀ x y, A (x + y) = A x * A y)
    (addB : ∀ x y, B (x + y) = B x * B y)
    (rel : ∀ x y (v : Rˣ), v.val = 1 + x * y →
      A x * B y = B ((v⁻¹).val * y) * D v * A ((v⁻¹).val * x))
    (v : Rˣ) (scale : D v * A (v⁻¹).val * (D v)⁻¹ = A v.val) :
    A v.val * B (-(v⁻¹).val) * A v.val = D v * (A 1 * B (-1) * A 1) := by
  have A0 : A 0 = 1 := by
    have h := addA 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := A 0) (by rw [mul_one, ← h])
  have B0 : B 0 = 1 := by
    have h := addB 0 0
    rw [add_zero] at h
    exact mul_left_cancel (a := B 0) (by rw [mul_one, ← h])
  have negA : ∀ x, A (-x) = (A x)⁻¹ := fun x =>
    eq_inv_of_mul_eq_one_left (by rw [← addA, neg_add_cancel, A0])
  have negB : ∀ x, B (-x) = (B x)⁻¹ := fun x =>
    eq_inv_of_mul_eq_one_left (by rw [← addB, neg_add_cancel, B0])
  have e : A (v.val - 1) * B 1 = B (v⁻¹).val * D v * A (1 - (v⁻¹).val) := by
    have h := rel (v.val - 1) 1 v (by ring)
    rwa [mul_one, mul_sub, Units.inv_mul, mul_one] at h
  have hinv : (A 1 * B (-1) * A 1)⁻¹ = A (-1) * B 1 * A (-1) := by
    rw [mul_inv_rev, mul_inv_rev, ← negA, ← negB, neg_neg, mul_assoc]
  rw [mul_inv_eq_iff_eq_mul] at scale
  have e2 : A v.val * A (-1) = A (v.val - 1) := by rw [← addA, sub_eq_add_neg]
  have e3 : B (-(v⁻¹).val) * B (v⁻¹).val = 1 := by rw [← addB, neg_add_cancel, B0]
  have e4 : A (1 - (v⁻¹).val) * A (-1) = A (-(v⁻¹).val) := by
    rw [← addA]
    congr 1
    ring
  have e5 : A (v⁻¹).val * A (-(v⁻¹).val) = 1 := by rw [← addA, add_neg_cancel, A0]
  rw [← mul_inv_eq_iff_eq_mul, hinv]
  calc A v.val * B (-(v⁻¹).val) * A v.val * (A (-1) * B 1 * A (-1))
      = A v.val * B (-(v⁻¹).val) * (A v.val * A (-1) * B 1) * A (-1) := by
        simp only [mul_assoc]
    _ = A v.val * (B (-(v⁻¹).val) * B (v⁻¹).val) * D v *
          (A (1 - (v⁻¹).val) * A (-1)) := by
        rw [e2, e]
        simp only [mul_assoc]
    _ = D v := by rw [e3, e4, mul_one, ← scale, mul_assoc, e5, mul_one]

end Algebra

section RankOne

variable {k : Type u} [Field k] {G : GroupScheme (Spec (CommRingCat.of k))}
  [IsAffineHom G.X.hom] {p : SplitPinning G} {c : p.base.support → ℤ}
  (r : KostantRootMaps p c) (a : p.base.support) (Z : Over (Spec (CommRingCat.of k)))

/-- The rank-one relation of the root maps on scalar points. -/
theorem rootPoint_gauss (x y : Γ(Z.left, ⊤)) (v : Γ(Z.left, ⊤)ˣ) (hv : v.val = 1 + x * y) :
    rootPoint (r.pos a) Z x * rootPoint (r.neg a) Z y =
    rootPoint (r.neg a) Z ((v⁻¹).val * y) *
      cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v *
      rootPoint (r.pos a) Z ((v⁻¹).val * x) := by
  let q := VectorGroup.scalarPoint (CommRingCat.of k) Z
  have h (b : Γ(Z.left, ⊤)) : RootCell.crd (q b) = b := by
    rw [RootCell.crd, VectorGroup.coordinates_scalarPoint]
  exact r.relation a Z (q x) (q y) (q ((v⁻¹).val * x)) (q ((v⁻¹).val * y)) v
    (by rwa [h, h]) (by rw [h, h]) (by rw [h, h])

/-- Conjugation by the positive-negative-positive word acts on torus points
through the reflection `𝟙 - root a ≫ coroot a`. -/
theorem rootWord_conjugates (t : Z ⟶ p.torus.X) :
    let n := rootPoint (r.pos a) Z 1 * rootPoint (r.neg a) Z (-1) * rootPoint (r.pos a) Z 1
    n * (t ≫ p.inclusion.hom.hom) * n⁻¹ =
      (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root a ≫
        p.rootDatum.coroot a)).hom.hom) ≫ p.inclusion.hom.hom := by
  intro n
  let v := cu (p.rootDatum.root a) t
  let d := cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a) v
  let x := t ≫ p.inclusion.hom.hom
  have hscale : d * rootPoint (r.pos a) Z (v⁻¹).val * d⁻¹ = rootPoint (r.pos a) Z v.val := by
    have h := r.pos_weight a Z ((Gm.pointsEquiv _ Z).symm v ≫
      (CommGroupScheme.groupHom (p.rootDatum.coroot a)).hom.hom) (v⁻¹).val
    rw [charValue_eq_cu, cu_cocharacterAt, KostantTransition.pairing_two, zpow_two,
      ← Units.val_mul, mul_inv_cancel_right] at h
    simp only [Category.assoc] at h
    unfold d
    rw [cocharacterPointAt_apply]
    exact h
  have ht : x * n * x⁻¹ = d * n := by
    refine Eq.trans ?_ (rankOne_scaled_word (rootPoint (r.pos a) Z) (rootPoint (r.neg a) Z)
      (cocharacterPointAt Z p.inclusion (p.rootDatum.coroot a)) (rootPoint_add _ _)
      (rootPoint_add _ _) (rootPoint_gauss r a Z) v hscale)
    have hp := r.pos_weight a Z t 1
    have hm := r.neg_weight a Z t (-1)
    rw [charValue_eq_cu, mul_one] at hp
    rw [charValue_eq_cu, cu_neg, mul_neg_one] at hm
    unfold n x
    unfold rootPoint v
    rw [← hm, ← hp]
    group
  have he : (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root a ≫
        p.rootDatum.coroot a)).hom.hom) ≫ p.inclusion.hom.hom = d⁻¹ * x := by
    have hneg : t ≫ (CommGroupScheme.groupHom
        (-(p.rootDatum.root a ≫ p.rootDatum.coroot a))).hom.hom =
        (t ≫ (CommGroupScheme.groupHom
          (p.rootDatum.root a ≫ p.rootDatum.coroot a)).hom.hom)⁻¹ :=
      congrArg Additive.toMul ((evalPoint t).map_neg _)
    rw [sub_eq_neg_add, comp_groupHom_add, hneg, comp_groupHom_comp,
      show (CommGroupScheme.groupHom (𝟙 p.torus)).hom.hom = 𝟙 p.torus.X from rfl,
      Category.comp_id, MonObj.mul_comp, GrpObj.inv_comp, Category.assoc]
    unfold d v cu x
    rw [cocharacterPointAt_apply, MulEquiv.symm_apply_apply]
  rw [he]
  change n * x * n⁻¹ = d⁻¹ * x
  rw [mul_inv_eq_iff_eq_mul] at ht
  rw [mul_inv_eq_iff_eq_mul, mul_assoc d⁻¹, ht, ← mul_assoc, inv_mul_cancel_left]

/-- Conjugation by the simple lift acts on the torus by the simple reflection. -/
theorem simpleLift_conjugates (t : Lie.AffinePoints p.torus.toGrp k) :
    r.simpleLift a * (t ≫ p.inclusion.hom.hom) * (r.simpleLift a)⁻¹ =
      (t ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root a ≫
        p.rootDatum.coroot a)).hom.hom) ≫ p.inclusion.hom.hom := by
  have h : r.simpleLift a =
      rootPoint (r.pos a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) 1 *
      rootPoint (r.neg a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) (-1) *
      rootPoint (r.pos a) ((algSpec (CommRingCat.of k)).obj (op (CommAlgCat.of k k))) 1 := by
    simp only [KostantRootMaps.simpleLift, simpleRootPoint, rootPoint,
      VectorGroup.affinePoint_eq_scalarPoint, map_neg, map_one]
  rw [h]
  exact rootWord_conjugates r a _ t

theorem ofIdx_inv (b : p.base.support) :
    (RootPairing.weylGroup.ofIdx p.rootDatum b.val)⁻¹ =
      RootPairing.weylGroup.ofIdx p.rootDatum b.val :=
  Subtype.ext (RootPairing.Equiv.reflection_inv _ _)

/-- Conjugation by a product of simple lifts acts on torus points through the
inverse of the corresponding Weyl word on characters. -/
theorem simpleWord_conjugates (L : List p.base.support) (t : Lie.AffinePoints p.torus.toGrp k) :
    ∃ t' : Lie.AffinePoints p.torus.toGrp k,
      (L.map r.simpleLift).prod * (t ≫ p.inclusion.hom.hom) * ((L.map r.simpleLift).prod)⁻¹ =
        t' ≫ p.inclusion.hom.hom ∧
      ∀ ψ, Lie.characterValue ψ t' = Lie.characterValue ((simpleWord p L)⁻¹ • ψ) t := by
  induction L generalizing t with
  | nil => exact ⟨t, by simp, fun ψ => by simp [simpleWord]⟩
  | cons b L ih =>
    obtain ⟨t₁, h₁, e₁⟩ := ih t
    refine ⟨t₁ ≫ (CommGroupScheme.groupHom (𝟙 p.torus - p.rootDatum.root b ≫
      p.rootDatum.coroot b)).hom.hom, ?_, fun ψ => ?_⟩
    · rw [List.map_cons, List.prod_cons, ← simpleLift_conjugates r b t₁, ← h₁]
      group
    · rw [← Lie.characterValue_comp, ← KostantTransition.reflected_character, e₁]
      have hw : simpleWord p (b :: L) =
          RootPairing.weylGroup.ofIdx p.rootDatum b.val * simpleWord p L := by
        simp [simpleWord]
      rw [hw, mul_inv_rev, mul_smul, ofIdx_inv]

end RankOne

section Pinned

open Nonstandard EquivariantCharacterValueDescent
open scoped GeometricLie

variable {D : BasedDatum.{i,x,y}} {R : Set D.I} {k : Type r} [Field k] [Finite k]
  {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {A : FieldFrame k F} {B : TameFrame A}
  {P : TameGrading B}

local notation "K" => SeparableClosure F

attribute [local instance] affineBaseChange

namespace PinnedData

/-- The Galois conjugate of an embedded torus point is the embedded inverse conjugate. -/
theorem includePoint_inverseConjugate (C : PinnedData R P) (σ : Gal(K/F))
    (h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K) :
    Lie.affineBaseChangeEquiv F K C.G K
        (inverseConjugate F K C.p.torus σ⁻¹ h ≫ C.p.toSplitPinning.inclusion.hom.hom) =
      σ • Lie.affineBaseChangeEquiv F K C.G K (h ≫ C.p.toSplitPinning.inclusion.hom.hom) := by
  refine (Lie.affineBaseChangeEquiv_target F K C.p.inclusion
    (inverseConjugate F K C.p.torus σ⁻¹ h)).trans ?_
  refine Eq.trans ?_ (congrArg (GaloisPoint.conjugate F K C.G σ)
    (Lie.affineBaseChangeEquiv_target F K C.p.inclusion h)).symm
  refine (congrArg (fun v => v ≫ C.p.inclusion.hom.hom)
    (affineBaseChangeEquiv_inverseConjugate F K C.p.torus σ⁻¹ h)).trans ?_
  exact (DFunLike.congr_fun
    (GroupScheme.affinePointsTarget_naturality C.p.torus.toGrp C.p.inclusion
      (CommAlgCat.ofHom σ.toAlgHom))
    (Lie.affineBaseChangeEquiv F K C.p.torus.toGrp K h)).symm

/-- The embedded torus of the chart is injective on points. -/
theorem Expansion.point_injective {C : PinnedData R P} {w : Words R} (e : C.Expansion w) :
    Function.Injective e.chart.point := by
  have : Mono C.p.toSplitPinning.inclusion.hom.hom := C.p.isMaximalTorus.2.1.mono_overHom
  intro h h' eq
  unfold Chart.point at eq
  apply (cancel_mono C.p.toSplitPinning.inclusion.hom.hom).mp
  apply (Lie.affineBaseChangeEquiv F K C.G K).injective
  exact mul_left_cancel (mul_right_cancel eq)

/-- A realized expansion satisfies the weight formula for every factorization
of the normalizer correction. -/
theorem Expansion.weightFormula {C : PinnedData R P} {w : Words R} (e : C.Expansion w)
    {t : Transport R k} (hr : e.chart.Realizes t) : C.WeightFormula t := by
  intro τ σ hσ z L hn χ
  have : Infinite F := Langlands.LocalField.infinite_of_isNonarchimedeanLocalField F
  have : Infinite K := Infinite.of_injective (algebraMap F K) (algebraMap F K).injective
  have hg : σ • C.g = C.g * Lie.affineBaseChangeEquiv F K C.G K
      ((z ≫ C.p.toSplitPinning.inclusion.hom.hom) * (L.map C.m.simpleLift).prod) := by
    rw [← hn, MulEquiv.apply_symm_apply, mul_inv_cancel_left]
  have key : ∀ h : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      ∃ h₃ : Lie.AffinePoints C.p.toSplitPinning.torus.toGrp K,
      σ • e.chart.point h = e.chart.point h₃ ∧ ∀ ψ : characterLattice C.p.toSplitPinning.torus,
      Lie.characterValue ψ h₃ = Lie.characterValue ((simpleWord C.p.toSplitPinning L)⁻¹ • ψ)
        (inverseConjugate F K C.p.torus σ⁻¹ h) := by
    intro h
    obtain ⟨h₃, e₃, c₃⟩ :=
      simpleWord_conjugates C.m L (inverseConjugate F K C.p.torus σ⁻¹ h)
    refine ⟨h₃, ?_, c₃⟩
    have hz : (z ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        (h₃ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        (z ≫ C.p.toSplitPinning.inclusion.hom.hom)⁻¹ =
          h₃ ≫ C.p.toSplitPinning.inclusion.hom.hom := by
      rw [← MonObj.mul_comp, ← GrpObj.inv_comp, ← MonObj.mul_comp, mul_inv_cancel_comm]
    have hc : ((z ≫ C.p.toSplitPinning.inclusion.hom.hom) * (L.map C.m.simpleLift).prod) *
        (inverseConjugate F K C.p.torus σ⁻¹ h ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        ((z ≫ C.p.toSplitPinning.inclusion.hom.hom) * (L.map C.m.simpleLift).prod)⁻¹ =
          h₃ ≫ C.p.toSplitPinning.inclusion.hom.hom := by
      rw [← hz, ← e₃]
      group
    change σ • (C.g * Lie.affineBaseChangeEquiv F K C.G K
        (h ≫ C.p.toSplitPinning.inclusion.hom.hom) * C.g⁻¹) =
      C.g * Lie.affineBaseChangeEquiv F K C.G K (h₃ ≫ C.p.toSplitPinning.inclusion.hom.hom) *
        C.g⁻¹
    rw [smul_mul', smul_mul', smul_inv', ← C.includePoint_inverseConjugate σ h, hg, ← hc]
    simp only [map_mul, map_inv]
    group
  have hχ : C.L.weight χ = characterLattice.galoisRepresentation F K C.p.torus σ⁻¹
      ((simpleWord C.p.toSplitPinning L)⁻¹ • C.L.weight (t.weight τ χ)) := by
    apply Chart.character_ext C.p.isSplitTorus
    intro h
    obtain ⟨h', eh', ch'⟩ := hr.torus τ σ hσ h
    have ch : σ (Lie.characterValue (C.L.weight χ) h : K) =
        (Lie.characterValue (C.L.weight (t.weight τ χ)) h' : K) := ch' χ
    obtain ⟨h₃, eh₃, ch₃⟩ := key h
    have e₃ : h' = h₃ := e.point_injective (eh'.symm.trans eh₃)
    subst e₃
    apply Units.ext
    apply σ.injective
    rw [ch, ch₃, characterValue_inverseConjugate]
    rfl
  rw [hχ, LeviHeightProof.galoisAction_weightEquiv, ← Module.End.mul_apply, ← map_mul,
    mul_inv_cancel, map_one, Module.End.one_apply, smul_inv_smul]

end PinnedData

/-- The weight formula holds for every realized pinned expansion. -/
theorem pinnedWeight : PinnedWeightStatement.{i,x,y,r,u} := by
  intro D R k _ _ F _ _ _ _ A B P C w e t hr
  exact e.weightFormula hr

end Pinned

end Langlands.Endoscopy.Weighted.Facet

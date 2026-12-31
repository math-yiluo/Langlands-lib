import Langlands.Endoscopy.Weighted.OrdinaryRankOneComparison
import Langlands.Endoscopy.Weighted.KostantBinary
import Langlands.GroupScheme.Rational.PieceTorusCharacter
import Langlands.GroupScheme.Rational.IndependentStandardCocharacter
import Langlands.GroupScheme.Reductive.SplitBorelCell

/-! # Aligning the simple root points by a single torus element -/

noncomputable section
universe u
open CategoryTheory AlgebraicGeometry Langlands.GroupScheme
open Langlands.GroupScheme.LocalSplitCell Langlands.GroupScheme.LinkedRootParametrization
open Langlands.Algebra.RankOneRelation
open scoped CategoryTheory.MonObj MonoidalCategory

namespace Langlands.Endoscopy.Weighted

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000
set_option maxRecDepth 10000

variable {k K : Type u} [Field k] [Field K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {H : GroupScheme (Spec (CommRingCat.of k))} [IsAffineHom H.X.hom]
  (p : SplitPinning G) (q : SplitPinning H) (φ : K ≃+* k)
  (f : rationalPoints G →* rationalPoints H) (i : p.base.support) (j : q.base.support)

/-- Unscaled comparison at a simple root. The source root maps may have
arbitrary normalization relative to the target ones. -/
structure SimpleRootImages : Prop where
  positive : f (p.normalizedSimpleRootParametrizations i).unitPoint ∈
    (RelativeRoot.subgroup q.inclusion (q.rootDatum.root j)).carrier (Over.mk (𝟙 _))
  negative : ∀ y ∈ (RelativeRoot.subgroup p.inclusion (-p.rootDatum.root i)).carrier
    (Over.mk (𝟙 _)), f y ∈ (RelativeRoot.subgroup q.inclusion (-q.rootDatum.root j)).carrier
      (Over.mk (𝟙 _))
  coroot : ∀ t, f (cocharacterPoint p.inclusion (p.rootDatum.coroot i) t) =
    cocharacterPoint q.inclusion (q.rootDatum.coroot j) (Units.map φ.toMonoidHom t)

namespace SimpleRootImages

private theorem pow_surjective [IsAlgClosed K] {d : ℤ} (hd : 0 < d) (t : Kˣ) :
    ∃ u : Kˣ, u ^ d = t := by
  have hn : 0 < d.toNat := by omega
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (t : K) hn
  have hnz : z ≠ 0 := by
    rintro rfl
    rw [zero_pow hn.ne'] at hz
    exact t.ne_zero hz.symm
  refine ⟨Units.mk0 z hnz, ?_⟩
  rw [← Int.toNat_of_nonneg hd.le, zpow_natCast]
  exact Units.ext hz

theorem torus_values [IsAlgClosed K] (b : p.base.support → Kˣ) :
    ∃ t : rationalPoints p.torus.toGrp, ∀ a : p.base.support,
      p.charEval (p.rootDatum.root a) t = b a := by
  classical
  have one (a : p.base.support) : ∃ t : rationalPoints p.torus.toGrp,
      ∀ j : p.base.support, p.charEval (p.rootDatum.root j) t = if j = a then b a else 1 := by
    obtain ⟨d, hd, ν, hν⟩ := p.isSplitTorus.exists_scaled_pairings
      (fun b : p.base.support => p.rootDatum.root b) p.linearIndependent_toRat_simpleRoot
      (fun j => if j = a then 1 else 0)
    obtain ⟨u, hu⟩ := pow_surjective hd (b a)
    refine ⟨p.torusCocharacterPoint ν u, fun j => ?_⟩
    rw [p.charEval_torusCocharacterPoint, hν]
    split <;> simp [hu]
  choose t ht using one
  refine ⟨∏ a, t a, fun a => ?_⟩
  rw [map_prod]
  simp [ht]

private theorem four_ne_one [CharZero k] :
    cocharacterPoint q.inclusion (q.rootDatum.coroot j) (Units.mk0 4 (by norm_num)) ≠ 1 := by
  intro he
  let t : kˣ := Units.mk0 4 (by norm_num)
  have : Mono q.inclusion.hom.hom.left := q.isMaximalTorus.2.1.mono
  have : Mono q.inclusion.hom.hom := Over.mono_of_mono_left _
  have ht : q.torusCocharacterPoint (q.rootDatum.coroot j) t = 1 := by
    apply (cancel_mono q.inclusion.hom.hom).mp
    rw [MonObj.one_comp]
    exact he
  have hc := q.charEval_torusCocharacterPoint (q.rootDatum.root j) (q.rootDatum.coroot j) t
  rw [ht, map_one, ← q.isRootDatum.1, q.rootDatum.root_coroot_two, zpow_two] at hc
  have hval : (1 : k) = 4 * 4 := congrArg Units.val hc
  norm_num at hval

private theorem nontrivial {L A B : Type*} [Field L] [CharZero L] [Group A] [Group B]
    (D : Data L A) (g : A →* B) (h4 : g (D.h (Units.mk0 4 (by norm_num))) ≠ 1) :
    g (D.xp 1) ≠ 1 := by
  intro hz
  have hww : (D.w 1 * D.w 1) * (D.w 1 * D.w 1) = 1 := by
    rw [D.w_one_mul_self, ← map_mul, neg_mul_neg, one_mul, map_one]
  have hw : g (D.w 1) = g (D.xm (-2)) := by
    rw [Data.w, inv_one, map_mul, map_mul, hz, mul_one, ← map_mul, ← D.xm_add]
    norm_num
  have hx : g (D.xm (-8)) = 1 := by
    have he := congrArg g hww
    simp only [map_mul, hw, map_one] at he
    rw [← map_mul, ← D.xm_add, ← map_mul, ← D.xm_add] at he
    convert he using 3
    norm_num
  let t : Lˣ := Units.mk0 2 two_ne_zero
  have h := congrArg g (D.h_xm t (-8))
  rw [map_mul, map_mul, hx, mul_one, map_inv, mul_inv_cancel,
    show (t : L)⁻¹ ^ 2 * -8 = -2 by change (2 : L)⁻¹ ^ 2 * -8 = -2; norm_num, ← hw] at h
  have hi := congrArg g (D.w_one_conj_h t)
  rw [map_mul, map_mul, map_inv, map_inv, ← h, one_mul, inv_one, mul_one] at hi
  apply h4
  rw [show (Units.mk0 (4 : L) (by norm_num)) = t * t by apply Units.ext; change (4 : L) = 2 * 2; norm_num,
    map_mul, map_mul]
  exact inv_eq_iff_mul_eq_one.mp hi.symm

variable {q p f φ i j} {c : q.base.support → ℤ} (r : KostantRootMaps q c)

private def rankOne {j : q.base.support} : Data k (rationalPoints H) :=
  let R := r.binaryRelations j
  ⟨R.x, R.y, R.h, R.x_add, R.y_add, R.conj_y, R.rel⟩

private theorem target_ne [CharZero k] (j : q.base.support) :
    rootPoint (r.pos j) (Over.mk (𝟙 _)) 1 ≠ 1 := by
  have he := nontrivial (rankOne (j := j) r) (MonoidHom.id _) (four_ne_one q j)
  change Geometry.Building.SplitIntegralPinning.fieldRootPoint (r.pos j) 1 ≠ 1 at he
  unfold Geometry.Building.SplitIntegralPinning.fieldRootPoint at he
  rw [map_one] at he
  exact he

private theorem source_ne [CharZero k] [CharZero K] (A : SimpleRootImages p q φ f i j) :
    f (p.normalizedSimpleRootParametrizations i).unitPoint ≠ 1 := by
  let X := p.normalizedSimpleRootParametrizations i
  have he : f (X.linked.pinnedData.h (Units.mk0 4 (by norm_num))) ≠ 1 := by
    change f (cocharacterPoint p.inclusion (p.rootDatum.coroot i) (Units.mk0 4 (by norm_num))) ≠ 1
    rw [A.coroot, show Units.map φ.toMonoidHom (Units.mk0 4 (by norm_num)) = Units.mk0 4 (by norm_num) from
      Units.ext (map_ofNat φ 4)]
    exact four_ne_one q j
  have hn := nontrivial X.linked.pinnedData f he
  change f (X.linked.xpPoint 1) ≠ 1 at hn
  rw [X.xpPoint_linked] at hn
  exact hn

private theorem scale [CharZero k] [CharZero K] [IsAlgClosed k]
    (A : SimpleRootImages p q φ f i j) :
    ∃ b : Kˣ, ∀ t : rationalPoints p.torus.toGrp, p.charEval (p.rootDatum.root i) t = b →
      f (rationalPoints.map p.inclusion t * (p.normalizedSimpleRootParametrizations i).unitPoint *
        (rationalPoints.map p.inclusion t)⁻¹) = rootPoint (r.pos j) (Over.mk (𝟙 _)) 1 := by
  let X := p.normalizedSimpleRootParametrizations i
  let Y := q.linkedRootParametrization j
  obtain ⟨x, hx⟩ := Y.exists_xpPoint_eq A.positive
  have hx0 : x ≠ 0 := by
    rintro rfl
    exact A.source_ne (hx.symm.trans Y.pinnedData.xp_zero)
  have hy : rootPoint (r.pos j) (Over.mk (𝟙 _)) 1 ∈
      (RelativeRoot.subgroup q.inclusion (q.rootDatum.root j)).carrier (Over.mk (𝟙 _)) :=
    MaximalSplitSubgroup.range_le_subgroup_of_isTorusEquivariant q.inclusion _ _
      (r.pos_weight j) _ (SubgroupFunctor.mem_range.mpr ⟨_, rfl⟩)
  obtain ⟨y, hy⟩ := Y.exists_xpPoint_eq hy
  have hy0 : y ≠ 0 := by
    rintro rfl
    exact target_ne r j (hy.symm.trans Y.pinnedData.xp_zero)
  obtain ⟨v, hv⟩ := pow_surjective (by decide : (0 : ℤ) < 2)
    (Units.mk0 y hy0 / Units.mk0 x hx0)
  let u := Units.map φ.symm.toMonoidHom v
  let t₀ := p.torusCocharacterPoint (p.rootDatum.coroot i) u
  refine ⟨p.charEval (p.rootDatum.root i) t₀, fun t ht => ?_⟩
  have he : rationalPoints.map p.inclusion t * X.unitPoint * (rationalPoints.map p.inclusion t)⁻¹ =
      rationalPoints.map p.inclusion t₀ * X.unitPoint * (rationalPoints.map p.inclusion t₀)⁻¹ := by
    have hu : X.unitPoint = X.linked.xpPoint 1 := by rw [X.xpPoint_linked]; rfl
    rw [hu, X.linked.conj_xpPoint, X.linked.conj_xpPoint]
    unfold SplitPinning.charEval at ht
    rw [ht]
  have hmap : f (rationalPoints.map p.inclusion t₀) =
      rationalPoints.map q.inclusion (q.torusCocharacterPoint (q.rootDatum.coroot j) v) := by
    have hv' : Units.map φ.toMonoidHom u = v := Units.ext (φ.apply_symm_apply _)
    rw [← q.cocharacterPoint_eq_map, ← hv', ← A.coroot]
    rfl
  rw [he, map_mul, map_mul, map_inv, hmap, ← hx, ← hy, Y.conj_xpPoint]
  apply congrArg Y.xpPoint
  change (q.charEval _ (q.torusCocharacterPoint _ _) : k) * x = y
  rw [q.charEval_torusCocharacterPoint, ← q.isRootDatum.1, q.rootDatum.root_coroot_two, hv]
  rw [Units.val_div_eq_div_val]
  exact div_mul_cancel₀ y hx0

/-- One torus point arranges all simple comparisons simultaneously. -/
theorem exists_comparison [CharZero k] [CharZero K] [IsAlgClosed k] [IsAlgClosed K]
    (e : p.base.support → q.base.support) (A : ∀ a, SimpleRootImages p q φ f a (e a)) :
    ∃ t : rationalPoints p.torus.toGrp,
      ∀ a, SimpleRootComparison p r φ
        (f.comp (MulAut.conj (rationalPoints.map p.inclusion t)).toMonoidHom) a (e a) := by
  choose b hb using fun a => scale r (A a)
  obtain ⟨t, ht⟩ := torus_values p b
  refine ⟨t, fun a => ⟨hb a t (ht a), ?_, ?_, ?_⟩⟩
  · exact (hb a t (ht a)).symm ▸ target_ne r (e a)
  · intro y hy
    apply (A a).negative
    let X := p.linkedRootParametrization a
    obtain ⟨x, rfl⟩ := X.exists_xmPoint_eq hy
    change rationalPoints.map p.inclusion t * X.xmPoint x * (rationalPoints.map p.inclusion t)⁻¹ ∈ _
    rw [X.conj_xmPoint]
    exact X.xmPoint_mem _
  · intro u
    rw [← (A a).coroot, MonoidHom.comp_apply]
    apply congrArg f
    rw [p.cocharacterPoint_eq_map]
    exact (((Commute.all t _).map (rationalPoints.map p.inclusion)).mul_inv_cancel)

end SimpleRootImages
end Langlands.Endoscopy.Weighted

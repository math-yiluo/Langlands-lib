import Langlands.Stabilization.Local.WeightedPadic.SingularOrbitalReduction
import Langlands.Endoscopy.LieTrace.OrbitalHoweProof
import Langlands.HarmonicAnalysis.Distribution.ClosedRestrictionProof
import Langlands.HarmonicAnalysis.Distribution.Haar
import Langlands.HarmonicAnalysis.UnitConjugation.RayGermConstant
import Langlands.Representation.Twist.ContinuousCharacterProof
import Langlands.HarmonicAnalysis.LinearHaarScaling
import Langlands.HarmonicAnalysis.FiniteDimensionalQuotient
import Langlands.Topology.LocallyProfiniteProof
import Mathlib.Tactic.Module

/-! # Dilation on adjoint null distributions -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy HarmonicAnalysis Endoscopy.LieTrace
open Endoscopy.Weighted.RationalLie (Space conjugation)
open scoped GroupScheme.Lie.FieldLie Endoscopy.Weighted.RationalLie Endoscopy.LieKernel.Instances
open AdjointDescent

namespace NullScaling

section Triple
variable {F : Type} [Field F] [CharZero F] {L : Type} [LieRing L] [LieAlgebra F L]
  {h z f : L}

private lemma shear (b : F) (H : IsSl2Triple h z f) :
    IsSl2Triple (h - (2*b) • z) z (f + b • h - (b^2) • z) := by
  have hz : ⁅h - (2*b) • z, z⁆ = (2 : F) • z := by
    rw [sub_lie, smul_lie, lie_self, smul_zero, sub_zero, H.lie_h_e_smul F]
  have hzh : ⁅z,h⁆ = -((2 : F) • z) := by rw [← H.lie_h_e_smul F, lie_skew]
  refine ⟨fun h0 => ?_, ?_, ?_, ?_⟩
  · rw [h0, zero_lie] at hz
    exact (smul_ne_zero (by norm_num : (2 : F) ≠ 0) H.e_ne_zero) hz.symm
  · rw [lie_sub, lie_add, lie_smul, lie_smul, H.lie_e_f, hzh, lie_self]
    module
  · simpa [two_smul] using hz
  · rw [lie_sub, lie_add, lie_smul, lie_smul, hz, sub_lie, sub_lie,
      smul_lie, smul_lie, H.lie_lie_smul_f F, H.lie_e_f, lie_self, hzh,
      ← Nat.cast_smul_eq_nsmul F, Nat.cast_ofNat]
    module

private lemma fourth (E : L ≃ₗ⁅F⁆ L) (b : F) (hb : 3 * b = -1)
    (hz : E z = (4 : F) • z) (hh : E (h - (2*b) • z) = h - (2*b) • z)
    (hf : (4 : F) • E (f + b • h - (b^2) • z) = f + b • h - (b^2) • z) :
    (4 : F) • E f = f + h - z := by
  rw [map_sub, map_smul, hz] at hh
  rw [map_sub, map_add, map_smul, map_smul, hz, eq_add_of_sub_eq hh] at hf
  have hb' : b = -1 / 3 := by linear_combination hb / 3
  subst b
  linear_combination (norm := module) hf

end Triple

section Points
variable {F : Type} [Field F] [CharZero F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom] {h z f : Space G}

private lemma scale (H : IsSl2Triple h z f) (t : Fˣ) :
    ∃ g : rationalPoints G, conjugation G g z = (t.val ^ 2) • z ∧
      conjugation G g h = h ∧ (t.val ^ 2) • conjugation G g f = f := by
  obtain ⟨g,hg⟩ := sl2Dilation G H t
  refine ⟨g, ?_, ?_, ?_⟩
  · change g • z = _
    simpa using hg z 2 (by simpa using H.lie_h_e_smul F)
  · change g • h = _
    simpa using hg h 0 (by simp)
  · change (t.val ^ 2) • (g • f) = f
    rw [hg f (-2) (by simpa using H.lie_lie_smul_f F), zpow_neg, zpow_ofNat,
      smul_inv_smul₀ (pow_ne_zero _ t.ne_zero)]

private lemma move (H : IsSl2Triple h z f) :
    ∃ g : rationalPoints G, (4 : F) • conjugation G g f = f + h - z := by
  obtain ⟨g,hz,hh,hf⟩ := scale (shear (-1/3 : F) H) (Units.mk0 2 (by norm_num))
  rw [show (Units.mk0 (2 : F) (by norm_num)).val ^ 2 = 4 by norm_num] at hz hf
  exact ⟨g, fourth _ _ (by norm_num) hz hh hf⟩

private lemma swap (H : IsSl2Triple h z f) : ∃ w : rationalPoints G, w • f = -z := by
  obtain ⟨g,hg⟩ := move H
  obtain ⟨k,hk⟩ := move H.symm
  refine ⟨k⁻¹ * g, ?_⟩
  rw [mul_smul, inv_smul_eq_iff]
  change conjugation G g f = conjugation G k (-z)
  apply smul_right_injective _ (by norm_num : (4 : F) ≠ 0)
  dsimp only
  rw [map_neg, smul_neg, hk, hg]
  abel

private lemma scale_commutator (H : IsSl2Triple h z f) (t : Fˣ)
    (χ : rationalPoints G →* ℂˣ) :
    ∃ a : rationalPoints G, χ a = 1 ∧ a • z = (t.val ^ 4) • z := by
  obtain ⟨g,hz,-,hf⟩ := scale H t
  obtain ⟨w, hw⟩ := swap H
  refine ⟨g * w * g⁻¹ * w⁻¹, by simp [mul_assoc], ?_⟩
  have hi : g⁻¹ • f = t.val ^ 2 • f := by
    rw [inv_smul_eq_iff]
    exact (show conjugation G g (t.val ^ 2 • f) = f by rw [map_smul, hf]).symm
  have hw' : w⁻¹ • z = -f := by
    rw [inv_smul_eq_iff]
    change z = conjugation G w (-f)
    rw [map_neg, show conjugation G w f = -z from hw, neg_neg]
  rw [mul_smul, mul_smul, mul_smul, hw']
  change conjugation G g (conjugation G w (conjugation G g⁻¹ (-f))) = _
  rw [map_neg, show conjugation G g⁻¹ f = _ from hi, map_neg, map_smul,
    show conjugation G w f = -z from hw, smul_neg, neg_neg, map_smul, hz, smul_smul,
    ← pow_add]

end Points

open LieAlgebra Langlands.Algebra Module

section Tangent
variable {F : Type} [Field F] {L : Type} [LieRing L] [LieAlgebra F L]
  [FiniteDimensional F L]

private lemma det_of_duality {V : Type} [AddCommGroup V] [Module F V] [FiniteDimensional F V]
    (i : V ≃ₗ[F] Dual F V) (e : V ≃ₗ[F] V) (s : F)
    (he : ∀ x y, i (e x) (e y) = s * i x y) :
    (LinearEquiv.det e).val ^ 2 = s ^ finrank F V := by
  have hi : e.toLinearMap.dualMap.comp (i.conj e.toLinearMap) = s • LinearMap.id := by
    apply LinearMap.ext
    intro φ
    apply LinearMap.ext
    intro a
    change i (e (i.symm φ)) (e a) = s * φ a
    rw [he, i.apply_symm_apply]
  have hd := congrArg LinearMap.det hi
  rw [LinearMap.det_comp, LinearMap.det_dualMap, LinearMap.det_smul, LinearMap.det_id,
    mul_one, Subspace.dual_finrank_eq, LinearEquiv.conj_apply, LinearMap.comp_assoc,
    LinearMap.det_conj] at hd
  rw [pow_two, LinearEquiv.coe_det]
  exact hd

private lemma tangentDual [IsKilling F (L ⧸ LieAlgebra.center F L)] (z : L) :
    ∃ i : (ad F L z).range ≃ₗ[F] Dual F (ad F L z).range,
      ∀ x y, i x ((ad F L z).rangeRestrict y) = killingForm F L x.val y := by
  let D := ad F L z
  let K := killingForm F L
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    (LinearMap.range_eq_top.mpr D.surjective_rangeRestrict)
  let B : D.range →ₗ[F] Dual F D.range := R.dualMap.comp (LinearMap.comp K D.range.subtype)
  have hb (x : D.range) (y : L) : B x (D.rangeRestrict y) = K x.val y := by
    obtain ⟨u,hu⟩ := x.property
    change K x.val (R (D.rangeRestrict y)) = _
    have hr : ⁅z,R (D.rangeRestrict y)⁆ = ⁅z,y⁆ :=
      congrArg Subtype.val (LinearMap.congr_fun hR (D.rangeRestrict y))
    have inv : ∀ v, K (D u) v = -K u ⁅z,v⁆ := LieModule.traceForm_lieInvariant F L L z u
    rw [← hu, inv, inv, hr]
  have hinj : Function.Injective B := by
    rw [injective_iff_map_eq_zero]
    intro x hx
    have hz : x.val ∈ LieAlgebra.center F L := by
      apply (centerQuotientLieHom_eq_zero_iff _).mp
      apply (IsKilling.killingForm_nondegenerate F (L ⧸ LieAlgebra.center F L)).1
      intro y
      obtain ⟨u,rfl⟩ := centerQuotientLieHom_surjective y
      rw [killingForm_centerQuotient, ← hb x u, hx]
      rfl
    have hd : x.val ∈ ((LieAlgebra.derivedSeries F L 1 : LieSubmodule F L L)).toSubmodule := by
      refine (congrArg (fun S : Submodule F L => x.val ∈ S) (coe_derivedSeries_one_eq F L)).mpr ?_
      obtain ⟨u,hu⟩ := x.property
      exact Submodule.subset_span ⟨z, u, hu⟩
    exact Subtype.ext (Submodule.disjoint_def.mp
      (isCompl_center_derived_of_isKilling_centerQuotient (K := F) (L := L)).disjoint _ hz hd)
  exact ⟨LinearEquiv.ofInjectiveOfFinrankEq B hinj Subspace.dual_finrank_eq.symm, hb⟩

private lemma tangentDet [IsKilling F (L ⧸ LieAlgebra.center F L)] (z : L)
    (g : L ≃ₗ⁅F⁆ L) (s : Fˣ) (hg : s.val • g z = z) :
    ∃ e : (ad F L z).range ≃ₗ[F] (ad F L z).range,
      (∀ x, (e x).val = s.val • g x.val) ∧
      (LinearEquiv.det e).val ^ 2 = s.val ^ finrank F (ad F L z).range := by
  let D := ad F L z
  let E := g.toLinearEquiv.trans (LinearEquiv.smulOfUnit s)
  have ed (u : L) : E (D u) = D (g u) := by
    change s.val • g ⁅z,u⁆ = ⁅z,g u⁆
    rw [g.map_lie, ← smul_lie, hg]
  let P : D.range →ₗ[F] D.range := (E.toLinearMap.comp D.range.subtype).codRestrict D.range
    (fun x => by obtain ⟨u,hu⟩ := x.property; exact ⟨g u, (ed u).symm.trans (congrArg E hu)⟩)
  let e := LinearEquiv.ofInjectiveOfFinrankEq P
    (fun _ _ h => Subtype.ext (E.injective (congrArg Subtype.val h))) rfl
  refine ⟨e, fun _ => rfl, ?_⟩
  obtain ⟨i,hi⟩ := tangentDual (F := F) z
  apply det_of_duality i
  intro x y
  obtain ⟨u,rfl⟩ := D.surjective_rangeRestrict y
  have hy : e (D.rangeRestrict u) = D.rangeRestrict (g u) := Subtype.ext (ed u)
  rw [hy, hi, hi]
  change killingForm F L (s.val • g x.val) (g u) = _
  rw [map_smul, LinearMap.smul_apply, killingForm_of_equiv_apply, smul_eq_mul]

private lemma rank_lt [IsKilling F (L ⧸ LieAlgebra.center F L)]
    (z : LieAlgebra.derivedSeries F L 1) (hz : z ≠ 0) :
    finrank F (ad F L z.val).range < finrank F (LieAlgebra.derivedSeries F L 1) := by
  rw [finrank_range_ad_eq_derivedPart, derivedPart_coe]
  let D := ad F (LieAlgebra.derivedSeries F L 1) z
  have h : 0 < finrank F D.ker := finrank_pos_iff.mpr
    ⟨⟨⟨z, show ⁅z,z⁆ = 0 from lie_self z⟩, 0, fun h => hz (congrArg Subtype.val h)⟩⟩
  exact (Nat.lt_add_of_pos_right h).trans_eq D.finrank_range_add_finrank_ker

end Tangent

open Asymptotics Set

section Slice
variable {F : Type} [NontriviallyNormedField F]
  {Y : Type} [NormedAddCommGroup Y] [NormedSpace F Y]
  {H : Type} [Group H] [TopologicalSpace H] [IsTopologicalGroup H] [MulAction H Y]

private lemma approx {f : Y → Y} {z : Y}
    (hf : HasStrictFDerivAt f (ContinuousLinearMap.id F Y) z)
    {C : Set Y} (hC : IsCompact C) (M : CosetLevel Y) :
    ∀ᶠ a : F in 𝓝 0, ∀ v ∈ C, a⁻¹ • (f (z + a • v) - f z - a • v) ∈ M.group := by
  apply hC.eventually_forall_of_forall_eventually
  intro v _
  let l := 𝓝 ((0 : F),v)
  have ht : Tendsto (fun p : F × Y => z + p.1 • p.2) l (𝓝 z) := by
    unfold l
    apply Continuous.tendsto' (by fun_prop)
    simp
  have h : (fun p : F × Y => f (z + p.1 • p.2) - f z - p.1 • p.2) =o[l] fun p => p.1 := by
    have hb : (fun p : F × Y => p.1 • p.2) =O[l] fun p => p.1 := by
      apply isBigO_iff.mpr
      refine ⟨‖v‖ + 1, ?_⟩
      filter_upwards [(continuous_snd.norm.tendsto ((0 : F),v)).eventually
        (gt_mem_nhds (show ‖v‖ < ‖v‖ + 1 by linarith))] with p hp
      rw [norm_smul, mul_comm]
      exact mul_le_mul_of_nonneg_right (le_of_lt hp) (norm_nonneg _)
    refine IsLittleO.trans_isBigO ?_ hb
    simpa [Function.comp_def] using hf.hasFDerivAt.isLittleO.comp_tendsto ht
  exact h.tendsto_inv_smul_nhds_zero.eventually (M.isOpen.eventually_mem M.group.zero_mem)

private lemma chart [CompleteSpace F] [FiniteDimensional F Y]
    {z : Y} {d : Y →L[F] Y} {e : Y → H} (he : ContinuousAt e 0) (h0 : e 0 = 1)
    (hd : HasStrictFDerivAt (fun p : Y × Y => (e p.2)⁻¹ • p.1)
      (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) (z, 0))
    {W : Submodule F Y} (hc : IsCompl d.toLinearMap.range W)
    {C : Set Y} (hs : ∀ g : H, ∀ x ∈ C, g • x ∈ C)
    (hw : ∀ᶠ w in 𝓝 (0 : Y), w ∈ W → z + w ∈ C → w = 0)
    {P : H → Prop} (hp : ∀ᶠ g in 𝓝 (1 : H), P g) (M : CosetLevel Y) :
    (∀ᶠ y in 𝓝 z, y ∈ C → ∃ g : H, P g ∧ g • z = y) ∧
    (∀ v ∈ d.toLinearMap.range, ∀ᶠ a : F in 𝓝 0, a ≠ 0 →
      ∃ g : H, P g ∧ a⁻¹ • (g • z - z) - v ∈ M.group) ∧
    (∀ B : Set Y, IsCompact B → ∀ᶠ a : F in 𝓝 0, a ≠ 0 →
      ∀ v ∈ B, z + a • v ∈ C → ∃ u ∈ d.toLinearMap.range, u - v ∈ M.group) := by
  have := FiniteDimensional.complete F Y
  let D := d.toLinearMap
  let T := D.range
  obtain ⟨R,hR⟩ := LinearMap.exists_rightInverse_of_surjective D.rangeRestrict
    (LinearMap.range_eq_top.mpr D.surjective_rangeRestrict)
  let w := (W.projection T hc.symm).toContinuousLinearMap
  let v := (R.comp (T.projectionOnto W hc)).toContinuousLinearMap
  let j := fun y : Y => (z + w y, v y)
  let f := fun y => (e (v y))⁻¹ • (z + w y)
  have hj : HasStrictFDerivAt j (w.prod v) 0 := by
    have ha := (w.prod v).hasStrictFDerivAt (x := 0)
    rw [show j = fun y => (z, (0 : Y)) + (w.prod v) y from
      funext fun y => Prod.ext rfl (zero_add _).symm]
    exact ha.const_add _
  have hf : HasStrictFDerivAt f (ContinuousLinearEquiv.refl F Y : Y →L[F] Y) 0 := by
    have h := hd
    rw [show (z, (0 : Y)) = j 0 by simp [j]] at h
    have hi : (ContinuousLinearMap.fst F Y Y + d ∘L ContinuousLinearMap.snd F Y Y) ∘L
        (w.prod v) = (ContinuousLinearEquiv.refl F Y : Y →L[F] Y) := by
      ext y
      change w y + D (R (T.projectionOnto W hc y)) = y
      have hr : D (R (T.projectionOnto W hc y)) = T.projection W hc y :=
        congrArg Subtype.val (LinearMap.congr_fun hR (T.projectionOnto W hc y))
      rw [hr]
      exact W.projection_add_projection_eq_self hc.symm y
    rw [← hi]
    exact h.comp (x := 0) hj
  have hf0 : f 0 = z := by simp [f,h0]
  have hg : ∀ᶠ x in 𝓝 (0 : Y), P (e (v x))⁻¹ := by
    have h : Tendsto (fun x => (e (v x))⁻¹) (𝓝 0) (𝓝 1) := by
      simpa only [Function.comp_def, h0, inv_one] using
        (he.tendsto.comp (v.continuous.tendsto' 0 0 (map_zero _))).inv
    exact h.eventually hp
  let b := hf.localInverse f (ContinuousLinearEquiv.refl F Y) 0
  have hb0 : b z = 0 := hf0 ▸ hf.localInverse_apply_image
  have hb : HasStrictFDerivAt b (ContinuousLinearMap.id F Y) z := by
    rw [← hf0]
    exact hf.to_localInverse
  have hbi : ∀ᶠ y in 𝓝 z, f (b y) = y := hf0 ▸ hf.eventually_right_inverse
  have ht := hb.continuousAt.tendsto
  rw [hb0] at ht
  have htop : ∀ᶠ y in 𝓝 z, y ∈ C → b y ∈ T ∧ (e (v (b y)))⁻¹ • z = y := by
    filter_upwards [hbi, (w.continuous.tendsto' 0 0 (map_zero _ ) |>.comp ht).eventually hw]
      with y hy hyw hcy
    have hwy : w (b y) = 0 := by
      apply hyw (W.projection_apply_mem hc.symm _)
      rw [← hy] at hcy
      simpa [f] using hs (e (v (b y))) _ hcy
    exact ⟨(W.projection_apply_eq_zero_iff hc.symm).mp hwy,
      by simpa [f,hwy] using hy⟩
  refine ⟨?_, ?_, ?_⟩
  · filter_upwards [htop, ht.eventually hg] with y hy hgy hcy
    exact ⟨_,hgy,(hy hcy).2⟩
  · intro x hx
    have hxw : w x = 0 := (W.projection_apply_eq_zero_iff hc.symm).mpr hx
    have hx' (a : F) : f (a • x) = (e (v (a • x)))⁻¹ • z := by simp [f,hxw]
    have ha : Tendsto (fun a : F => a • x) (𝓝 0) (𝓝 0) :=
      (continuous_id.smul continuous_const).tendsto' _ _ (zero_smul F _)
    filter_upwards [approx (F := F) hf (isCompact_singleton (x := x)) M, ha.eventually hg]
      with a hax hga ha0
    refine ⟨_,hga,?_⟩
    have h := hax x rfl
    rwa [zero_add, hx', hf0, smul_sub, inv_smul_smul₀ ha0] at h
  · intro B hB
    filter_upwards [approx hb hB M,
      hB.eventually_forall_of_forall_eventually (x₀ := (0 : F))
        (P := fun a x => z + a • x ∈ C → b (z + a • x) ∈ T) (by
          intro x _
          have h : Tendsto (fun p : F × Y => z + p.1 • p.2) (𝓝 (0,x)) (𝓝 z) := by
            apply Continuous.tendsto' (by fun_prop)
            simp
          exact (h.eventually htop).mono fun _ h hx => (h hx).1)] with a ha hat ha0 x hx hxc
    refine ⟨_, T.smul_mem a⁻¹ (hat x hx hxc), ?_⟩
    have h := ha x hx
    rwa [hb0, sub_zero, smul_sub, inv_smul_smul₀ ha0] at h

end Slice

section Geometry
open Langlands.AlgebraicGeometry.PointTopology LieKernel
open scoped Matrix

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : Datum F)

private def cap (r : ℕ) : Set (Space A.G) :=
  {x | NullDirection A.G x ∧ finrank F (ad F (Space A.G) x).range ≤ r}

private lemma closed_cap (r : ℕ) : IsClosed (cap A r) := by
  have : T2Space F := BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space A.G) := ⟨rfl⟩
  apply isOpen_compl_iff.mp
  apply isOpen_iff_mem_nhds.mpr
  intro x hx
  by_cases hn : NullDirection A.G x
  · obtain ⟨W,hW⟩ := (ad F (Space A.G) x).range.exists_isCompl
    filter_upwards [eventually_adjointRange_compl hW] with y hy h
    exact hx ⟨hn, hy.1.trans h.2⟩
  · unfold NullDirection at hn
    push Not at hn
    obtain ⟨p,hp,hi,hp0⟩ := hn
    filter_upwards [(isClosed_eq hp (continuous_const (y := p 0))).isOpen_compl.mem_nhds hp0]
      with y hy h
    exact hy (h.1 p hp hi)

private lemma cap_smul (r : ℕ) (s : Fˣ) (x : Space A.G) (hx : x ∈ cap A r) :
    s.val • x ∈ cap A r := by
  refine ⟨fun p hp hi => ?_, ?_⟩
  · have h := hx.1 (fun y => p (s.val • y)) (hp.comp (show Continuous (fun y : Space A.G => s.val • y) from
        (IsModuleTopology.continuous_of_linearMap (s.val • (LinearMap.id : Space A.G →ₗ[F] Space A.G)))))
      (fun g y => by rw [← hi g (s.val • y)]; exact congrArg p (map_smul (conjugation A.G g) s.val y).symm)
    rwa [smul_zero] at h
  · rw [map_smul, LinearMap.range_smul _ _ s.ne_zero]
    exact hx.2

private lemma cap_conj (r : ℕ) (g : rationalPoints A.G) (x : Space A.G) (hx : x ∈ cap A r) :
    g • x ∈ cap A r := by
  refine ⟨fun p hp hi => (hi g x).trans (hx.1 p hp hi), ?_⟩
  let E := conjugation A.G g
  let D := ad F (Space A.G) x
  have he : (ad F (Space A.G) (g • x)).range = D.range.map E.toLinearEquiv.toLinearMap := by
    ext y
    constructor
    · rintro ⟨u,rfl⟩
      exact ⟨D (E.symm u), ⟨_, rfl⟩, (E.map_lie x (E.symm u)).trans (by rw [E.apply_symm_apply]; rfl)⟩
    · rintro ⟨_,⟨u,rfl⟩,rfl⟩
      exact ⟨E u, (E.map_lie x u).symm⟩
  rw [he, ← (Submodule.equivMapOfInjective _ E.toLinearEquiv.injective D.range).finrank_eq]
  exact hx.2

private def good (M : CosetLevel (Space A.G)) (g : rationalPoints A.G) : Prop :=
  A.χ g = 1 ∧ (fun y : Space A.G => g • y) '' (M.group : Set (Space A.G)) = M.group

private lemma eventually_good (M : CosetLevel (Space A.G)) : ∀ᶠ g in 𝓝 1, good A M g := by
  have : LocallyCompactSpace (rationalPoints A.G) := rationalPoint_locallyCompactSpace F A.G
  have : TotallyDisconnectedSpace (rationalPoints A.G) :=
    rationalPoint_totallyDisconnectedSpace_of_localField F A.G.X
  have : NonarchimedeanGroup (rationalPoints A.G) := by
    constructor
    intro U hU
    obtain ⟨K, _, hK⟩ := ((Langlands.Topology.LocallyProfiniteProof.vanDantzig
      (rationalPoints A.G)).mp Langlands.Topology.isLocallyProfinite_of_mathlib).2 U hU
    exact ⟨K,hK⟩
  have hc : Continuous A.χ := by
    apply Units.continuous_iff.mpr
    refine ⟨A.continuous, ?_⟩
    simpa only [Function.comp_def, map_inv] using A.continuous.comp continuous_inv
  have ho := Langlands.isOpen_ker_of_continuous_complex_character A.χ hc
  have : ContinuousSMul (rationalPoints A.G) (Space A.G) := Weighted.RationalLie.adjoint_continuous A.G
  have h : ∀ᶠ g : rationalPoints A.G in 𝓝 1, ∀ y ∈ M.group, g • y ∈ M.group := by
    apply M.isCompact.eventually_forall_of_forall_eventually
    intro y hy
    exact (continuous_smul.tendsto ((1 : rationalPoints A.G), y)).eventually
      (M.isOpen.eventually_mem (by simpa using hy))
  have hi : Tendsto (fun g : rationalPoints A.G => g⁻¹) (𝓝 1) (𝓝 1) := by
    simpa using continuous_inv.tendsto (1 : rationalPoints A.G)
  filter_upwards [ho.mem_nhds A.χ.ker.one_mem, h, hi.eventually h] with g hg hk hki
  refine ⟨hg, Set.Subset.antisymm ?_ ?_⟩
  · rintro _ ⟨y,hy,rfl⟩
    exact hk y hy
  · intro y hy
    exact ⟨_, hki y hy, smul_inv_smul _ _⟩

variable [CharZero F]

set_option maxHeartbeats 2000000 in
open HarmonicAnalysis.UnitConjugation AmbientExponentialProof
  CharZeroLocalField CartanExponentialProof Weighted.LocalExp GroupScheme.Lie in
private lemma geometry {r : ℕ} {z : Space A.G} (hz : z ≠ 0) (hn : NullDirection A.G z)
    (hr : finrank F (ad F (Space A.G) z).range = r) (M : CosetLevel (Space A.G)) :
    (∀ᶠ y in 𝓝 z, y ∈ cap A r → ∃ g : rationalPoints A.G, good A M g ∧ g • z = y) ∧
    (∀ v ∈ (ad F (Space A.G) z).range, ∀ᶠ a : F in 𝓝 0, a ≠ 0 →
      ∃ g : rationalPoints A.G, good A M g ∧ a⁻¹ • (g • z - z) - v ∈ M.group) ∧
    (∀ B : Set (Space A.G), IsCompact B → ∀ᶠ a : F in 𝓝 0, a ≠ 0 →
      ∀ v ∈ B, z + a • v ∈ cap A r → ∃ u ∈ (ad F (Space A.G) z).range, u - v ∈ M.group) := by
  classical
  have : T2Space F := Langlands.BruhatTits.localField_t2Space F
  have : IsModuleTopology F (Space A.G) := ⟨rfl⟩
  let := LocalGalois.localNormedField F
  let := LocalGalois.localNormedField_ultrametric F
  let := LocalGalois.localNormedField_complete F
  let := local_nonarchimedean F
  let : ProperSpace F := ProperSpace.of_nontriviallyNormedField_of_weaklyLocallyCompactSpace F
  obtain ⟨n, ρ, hρ, hgen⟩ := exists_generating_representation A.G
  let := supRing F n
  let := supAlgebra F n
  let : IsUltrametricDist (Matrix (Fin n) (Fin n) F) :=
    Langlands.UltrametricMatrix.isUltrametricDist
  have : @CompleteSpace (Matrix (Fin n) (Fin n) F) (supRing F n).toUniformSpace :=
    inferInstanceAs (CompleteSpace (Fin n → Fin n → F))
  have hmono : Mono ρ.hom.hom := hρ.mono_overHom
  let d := ρ.kernelDifferential F
  have hde : Topology.IsEmbedding d := isEmbedding_kernelDifferential hmono
  have hdi : Function.Injective d := kernelDifferential_injective ρ hmono
  let N0 : NormedAddCommGroup (Space A.G) :=
    NormedAddCommGroup.induced (Space A.G) (Matrix (Fin n) (Fin n) F) d hdi
  let metric : MetricSpace (Space A.G) := N0.toMetricSpace.replaceTopology hde.eq_induced
  let NG : NormedAddCommGroup (Space A.G) :=
    { N0 with toMetricSpace := metric, dist_eq := N0.dist_eq }
  let : NormedSpace F (Space A.G) := ⟨fun c v => by
    change ‖d (c • v)‖ ≤ ‖c‖ * ‖d v‖
    rw [map_smul]
    exact norm_smul_le c (d v)⟩
  let : IsUltrametricDist (Space A.G) := ⟨fun a b c => by
    change ‖d a - d c‖ ≤ max ‖d a - d b‖ ‖d b - d c‖
    simpa only [dist_eq_norm] using dist_triangle_max (d a) (d b) (d c)⟩
  -- the exponential chart
  have : Fact (residueChar F).Prime := ⟨residueChar_prime F⟩
  obtain ⟨R, hR, hR1, hRp⟩ := exists_radius F
  have hp := residue_norm_lt_one F
  have hbd := factorial_bound (norm_nat_lt_one hp) hR hR1.le hRp
  obtain ⟨e, hsrc, -, he⟩ := exists_chart hgen hR hR1.le hbd hρ hp
  let ρ' : rationalPoints A.G →* Matrix (Fin n) (Fin n) F :=
    (Units.coeHom _).comp ρ.rationalMatrix
  let i : Space A.G →L[F] Matrix (Fin n) (Fin n) F := ⟨d, hde.continuous⟩
  have h0 : (0 : Space A.G) ∈ e.source := by
    rw [hsrc]
    change ‖d 0‖ < R
    rw [d.map_zero, norm_zero]
    exact hR
  have he0 : e 0 = 1 := eq_one_of_matrix_eq_exp_zero hgen (he 0 h0).2
  have hrep : ∀ y ∈ e.source, ρ' (e y) = NormedSpace.exp (i y) := fun y hy => (he y hy).2
  have hact : ∀ (g : rationalPoints A.G) (y : Space A.G), i (g • y) = ρ' g * i y * ρ' g⁻¹ :=
    fun g y => WeylConcrete.kernelDifferential_smul ρ g y

  let D := LinearMap.toContinuousLinearMap (LieAlgebra.ad F (Space A.G) z)
  have hd := WeylExpChart.hasStrictFDerivAt_orbit i ρ' e hde h0 hrep hact z D
    (fun m => ρ.kernelDifferential_commutator F z m)
  have hc := e.continuousAt h0
  obtain ⟨h,f,H⟩ := nullTriple A.G A.reductive z hz hn
  obtain ⟨W,hW,-,hw⟩ := normalSlice (k := F) H
  refine chart hc he0 hd hW (cap_conj A r) ?_ (eventually_good A M) M
  have hnz : ∀ᶠ w in 𝓝 (0 : Space A.G), z + w ≠ 0 := by
    have h : Tendsto (fun w => z + w) (𝓝 0) (𝓝 z) :=
      Continuous.tendsto' (by fun_prop) _ _ (add_zero _)
    exact h.eventually (isOpen_ne.eventually_mem hz)
  filter_upwards [hw,hnz] with w hwr hwz hwW hwc
  by_contra hne
  have hgt := hwr hwW hne (nullTriple A.G A.reductive _ hwz hwc.1)
  exact hgt.not_ge (hr ▸ hwc.2)

end Geometry

open Hecke.TestFunction

section Cosets
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

private abbrev ball (M : CosetLevel Y) (x : Y) := latticeCosetTest M.group M.isOpen M.isCompact x

open Classical in
private lemma ball_apply (M : CosetLevel Y) (x y : Y) :
    ball M x y = if y - x ∈ M.group then 1 else 0 := by
  rw [ball, latticeCosetTest_apply]
  have h : QuotientAddGroup.mk' M.group y = QuotientAddGroup.mk' M.group x ↔ y - x ∈ M.group := by
    rw [← sub_eq_zero, ← map_sub]
    exact QuotientAddGroup.eq_zero_iff _
  simp only [h]

private lemma ball_eq (M : CosetLevel Y) {x y : Y} (h : x - y ∈ M.group) :
    ball M x = ball M y := by
  have hq : QuotientAddGroup.mk' M.group x = QuotientAddGroup.mk' M.group y := by
    rw [← sub_eq_zero, ← map_sub]
    exact (QuotientAddGroup.eq_zero_iff _).mpr h
  ext u
  rw [ball, ball, latticeCosetTest_apply, latticeCosetTest_apply, hq]

private def meet (M N : CosetLevel Y) : CosetLevel Y where
  group := M.group ⊓ N.group
  isOpen := M.isOpen.inter N.isOpen
  isCompact := M.isCompact.inter_right (N.group.isClosed_of_isOpen N.isOpen)

private def transport (M : CosetLevel Y) (e : Y ≃ₜ+ Y) : CosetLevel Y where
  group := M.group.map e.toAddEquiv.toAddMonoidHom
  isOpen := e.toHomeomorph.isOpenMap _ M.isOpen
  isCompact := M.isCompact.image e.continuous

private lemma ball_transport (M : CosetLevel Y) (e : Y ≃ₜ+ Y) (x y : Y) :
    ball (transport M e) (e x) (e y) = ball M x y :=
  (Howe.coset_transport e M (transport M e) rfl x y).symm

private lemma coarse {L M : CosetLevel Y} (hML : M.group ≤ L.group)
    (U : ℕ → Distribution Y) (h : ∀ x, ∀ᶠ n in atTop, U n (ball M x) = 0) :
    ∀ᶠ n in atTop, U n (ball L 0) = 0 := by
  obtain ⟨Q,_,_,b,_,hs⟩ := CosetDescent.sum_refinement U L M hML
  have hall : ∀ᶠ n in atTop, ∀ i, U n (ball M (0 + b i)) = 0 :=
    eventually_all.mpr fun i => h _
  filter_upwards [hall] with n hn
  have ht := congrFun (hs 0) n
  rw [Finset.sum_apply] at ht
  exact ht.trans (Finset.sum_eq_zero fun i _ => hn i)

private lemma proportional (L N : CosetLevel Y) (T : Set Y)
    (U : ℕ → Distribution Y) (H : Distribution Y)
    (hs : ∀ x, (∀ t ∈ T, t - x ∉ (meet L N).group) →
      H (ball (meet L N) x) = 0 ∧ ∀ᶠ n in atTop, U n (ball (meet L N) x) = 0)
    (ht : ∀ x ∈ T, H (ball (meet L N) x) = H (ball (meet L N) 0) ∧
      ∀ᶠ n in atTop, U n (ball (meet L N) x) = U n (ball (meet L N) 0))
    (hp : H (ball (meet L N) 0) ≠ 0) :
    ∀ᶠ n in atTop, H (ball L 0) * U n (ball N 0) = H (ball N 0) * U n (ball L 0) := by
  let M := meet L N
  let V := fun n => H (ball M 0) • U n - U n (ball M 0) • H
  have h (x : Y) : ∀ᶠ n in atTop, V n (ball M x) = 0 := by
    by_cases hex : ∃ t ∈ T, t - x ∈ M.group
    · obtain ⟨t,ht',he⟩ := hex
      rw [← ball_eq M he]
      obtain ⟨hh,hu⟩ := ht t ht'
      filter_upwards [hu] with n hn
      change H (ball M 0) * U n (ball M t) - U n (ball M 0) * H (ball M t) = 0
      rw [hn, hh, mul_comm, sub_self]
    · push Not at hex
      obtain ⟨hh,hu⟩ := hs x hex
      filter_upwards [hu] with n hn
      change H (ball M 0) * U n (ball M x) - U n (ball M 0) * H (ball M x) = 0
      rw [hn, hh, mul_zero, mul_zero, sub_self]
  filter_upwards [coarse (L := L) inf_le_left V h, coarse (L := N) inf_le_right V h]
    with n hl hn
  change H (ball M 0) * U n (ball L 0) - U n (ball M 0) * H (ball L 0) = 0 at hl
  change H (ball M 0) * U n (ball N 0) - U n (ball M 0) * H (ball N 0) = 0 at hn
  apply mul_left_cancel₀ hp
  change H (ball M 0) * _ = H (ball M 0) * _
  linear_combination H (ball L 0) * hn - H (ball N 0) * hl

end Cosets

section TangentHaar
variable {F : Type} [Field F]
  {Y : Type} [AddCommGroup Y] [Module F Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y]
  (T : Submodule F Y) [MeasurableSpace T] [BorelSpace T] (hT : IsClosed (T : Set Y))
  (vol : Measure T) [vol.IsAddHaarMeasure]

private def tangentHaar : Distribution Y :=
  (Distribution.ofMeasure vol).comp (SchwartzBruhat.restrictClosed hT)

omit [IsTopologicalAddGroup Y] in
private lemma tangentHaar_apply (f : SchwartzBruhat Y) :
    tangentHaar T hT vol f = ∫ t : T, f t.val ∂vol := rfl

private lemma haar_pos (M : CosetLevel Y) : tangentHaar T hT vol (ball M 0) ≠ 0 := by
  classical
  let S : Set T := Subtype.val ⁻¹' (M.group : Set Y)
  have ho : IsOpen S := M.isOpen.preimage continuous_subtype_val
  have hc : IsCompact S := hT.isClosedEmbedding_subtypeVal.isCompact_preimage M.isCompact
  have hn : S.Nonempty := ⟨0,M.group.zero_mem⟩
  have he : (fun t : T => ball M 0 t.val) = S.indicator (fun _ => (1 : ℂ)) := by
    funext t
    rw [ball_apply, sub_zero]
    simp [S, Set.indicator]
  rw [tangentHaar_apply, he, integral_indicator_const (1 : ℂ) ho.measurableSet, Complex.real_smul, mul_one]
  exact Complex.ofReal_ne_zero.mpr (ENNReal.toReal_ne_zero.mpr
    ⟨(ho.measure_pos vol hn).ne',hc.measure_lt_top.ne⟩)

private lemma haar_shift (M : CosetLevel Y) (x : T) :
    tangentHaar T hT vol (ball M x.val) = tangentHaar T hT vol (ball M 0) := by
  rw [tangentHaar_apply, tangentHaar_apply,
    ← integral_add_left_eq_self (fun t : T => ball M x.val t.val) x]
  apply integral_congr_ae
  filter_upwards with y
  rw [Submodule.coe_add, ball_apply, ball_apply, add_sub_cancel_left, sub_zero]

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

private lemma haar_transport [FiniteDimensional F T] [IsModuleTopology F T]
    (L : CosetLevel Y) (E : Y ≃ₜ+ Y) (e : T ≃ₗ[F] T)
    (he : ∀ t, (e t).val = E t.val) :
    tangentHaar T hT vol (ball (transport L E) 0) = (distribHaarChar F (LinearEquiv.det e) : ℝ) *
      tangentHaar T hT vol (ball L 0) := by
  have hc := IsModuleTopology.continuous_of_linearMap e.symm.toLinearMap
  have hce : MeasurableEmbedding e.symm :=
    (Homeomorph.mk e.symm.toEquiv hc (IsModuleTopology.continuous_of_linearMap e.toLinearMap)).measurableEmbedding
  have H := hce.integral_map («μ» := vol) (fun t : T => ball L 0 t.val)
  have hd : (distribHaarChar F (LinearEquiv.det e)⁻¹)⁻¹ = distribHaarChar F (LinearEquiv.det e) := by
    have hn := (Group.isUnit (LinearEquiv.det e)⁻¹).map (distribHaarChar F)
    apply mul_left_cancel₀ hn.ne_zero
    rw [mul_inv_cancel₀ hn.ne_zero, ← map_mul, inv_mul_cancel, map_one]
  rw [map_linearEquiv_addHaar, LinearEquiv.det_symm, map_inv, hd, integral_smul_nnreal_measure] at H
  rw [tangentHaar_apply, tangentHaar_apply, ← show
    (distribHaarChar F (LinearEquiv.det e) : ℝ) • (∫ t : T, ball L 0 t.val ∂vol) =
      (distribHaarChar F (LinearEquiv.det e) : ℝ) * (∫ t : T, ball L 0 t.val ∂vol) from
        Complex.real_smul]
  refine Eq.trans ?_ H.symm
  apply integral_congr_ae
  filter_upwards with y
  have h := ball_transport L E 0 (e.symm y).val
  rwa [map_zero, ← he, e.apply_symm_apply] at h

end TangentHaar

open UnitConjugation

section Zoom
variable {F : Type} [Field F] {Y : Type} [AddCommGroup Y] [Module F Y]
  [TopologicalSpace Y] [IsTopologicalAddGroup Y] [ContinuousConstSMul F Y]

private def zoom (z : Y) (a : Fˣ) : SchwartzBruhat Y ≃ₗ[ℂ] SchwartzBruhat Y :=
  pullback ((Homeomorph.subRight z).trans (Homeomorph.smulOfNeZero a.val⁻¹ (inv_ne_zero a.ne_zero)))

private lemma zoom_apply (z : Y) (a : Fˣ) (f : SchwartzBruhat Y) (y : Y) :
    zoom z a f y = f (a.val⁻¹ • (y - z)) := rfl

private lemma zoom_zero (z : Y) (a : Fˣ) (M : CosetLevel Y) (v y : Y) :
    zoom z a (ball M v) (z + a.val • y) = ball M v y := by
  rw [zoom_apply, add_sub_cancel_left, inv_smul_smul₀ a.ne_zero]

private lemma zoom_shift (z : Y) (a : Fˣ) (M : CosetLevel Y) (g : Y ≃ₗ[F] Y)
    (hg : g '' (M.group : Set Y) = M.group) (v : Y)
    (hv : a.val⁻¹ • (g z - z) - v ∈ M.group) (y : Y) :
    zoom z a (ball M v) (g y) = zoom z a (ball M 0) y := by
  have hg' (u : Y) : g u ∈ M.group ↔ u ∈ M.group := by
    change g u ∈ (M.group : Set Y) ↔ _
    rw [← hg, g.injective.mem_set_image]
    rfl
  have he : a.val⁻¹ • (g y - z) - v = g (a.val⁻¹ • (y - z)) + (a.val⁻¹ • (g z - z) - v) := by
    rw [map_smul, map_sub, smul_sub, smul_sub, smul_sub]
    abel
  rw [zoom_apply, zoom_apply, ball_apply, ball_apply, sub_zero, he]
  rw [M.group.add_mem_cancel_right hv, hg']

private lemma zoom_transport (z : Y) (a : Fˣ) (M : CosetLevel Y)
    (E : Y ≃ₜ+ Y) (e : Y ≃ₗ[F] Y) (he : ∀ x, E x = e x) (hz : e z = z) (x : Y) :
    zoom z a (ball (transport M E) 0) (e x) = zoom z a (ball M 0) x := by
  have h := ball_transport M E 0 (a.val⁻¹ • (x - z))
  rwa [map_zero, he, map_smul, map_sub, hz, ← zoom_apply, ← zoom_apply] at h

end Zoom

section Adjoint
open Langlands.AlgebraicGeometry.PointTopology
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] (A : Datum F)

private def fixed (D : Distribution (Space A.G)) : Prop :=
  ∀ g : rationalPoints A.G, A.χ g = 1 → ∀ f h : SchwartzBruhat (Space A.G),
    (∀ y, h (g • y) = f y) → D h = D f

private def diff {Y : Type} [AddCommGroup Y] [Module F Y] [TopologicalSpace Y]
    [ContinuousConstSMul F Y] (s : Fˣ) (c : ℂ) (D : Distribution Y) : Distribution Y :=
  D.comp (scalarDilation s).toLinearMap - c • D

private lemma diff_fixed (s : Fˣ) (c : ℂ) {D : Distribution (Space A.G)} (hD : fixed A D) :
    fixed A (diff s c D) := by
  intro g hg f h he
  have hh := hD g hg (scalarDilation s f) (scalarDilation s h) (by
    intro y
    simp only [scalarDilation_apply, Units.smul_def, Units.val_inv_eq_inv_val]
    change h (s.val⁻¹ • conjugation A.G g y) = f (s.val⁻¹ • y)
    rw [← map_smul]
    exact he _)
  change D (scalarDilation s h) - c * D h = D (scalarDilation s f) - c * D f
  rw [hh, hD g hg f h he]

private lemma diff_cap (s : Fˣ) (c : ℂ) (r : ℕ) {D : Distribution (Space A.G)}
    (hD : D ∈ Distribution.supportedOn (cap A r)) :
    diff s c D ∈ Distribution.supportedOn (cap A r) := by
  intro f hf
  change D (scalarDilation s f) - c * D f = 0
  rw [hD (scalarDilation s f) (fun y hy => hf ((s⁻¹).val • y) (cap_smul A r s⁻¹ y hy)), hD f hf, mul_zero, sub_zero]

private lemma char_det (t d : Fˣ) (r : ℕ) (h : d.val ^ 2 = (t.val ^ 4) ^ r) :
    (distribHaarChar F d : ℝ) = (distribHaarChar F t : ℝ) ^ (2*r) := by
  have hu : d ^ 2 = (t ^ 4) ^ r := Units.ext (by simpa only [Units.val_pow_eq_pow_val] using h)
  have hh := congrArg (distribHaarChar F) hu
  rw [map_pow, map_pow, map_pow, ← pow_mul, show 4*r = 2*r*2 by omega, pow_mul] at hh
  have he : distribHaarChar F d = distribHaarChar F t ^ (2*r) := by
    exact (sq_eq_sq₀ (by positivity) (by positivity)).mp hh
  rw [he, NNReal.coe_pow]

variable [CharZero F]

variable [IsTopologicalAddGroup (Space A.G)]

set_option maxHeartbeats 1200000 in
private lemma compare (a : ℕ → Fˣ) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    {r : ℕ} {z : Space A.G} (hz : z ≠ 0) (hn : NullDirection A.G z)
    (hr : finrank F (ad F (Space A.G) z).range = r)
    {D : Distribution (Space A.G)} (hfix : fixed A D)
    (hs : D ∈ Distribution.supportedOn (cap A r)) (L : CosetLevel (Space A.G))
    (E : Space A.G ≃ₜ+ Space A.G)
    (e : (ad F (Space A.G) z).range ≃ₗ[F] (ad F (Space A.G) z).range)
    (he : ∀ t, (e t).val = E t.val) :
    ∀ᶠ n in atTop, D (zoom z (a n) (ball (transport L E) 0)) =
      (distribHaarChar F (LinearEquiv.det e) : ℝ) * D (zoom z (a n) (ball L 0)) := by
  let T := (ad F (Space A.G) z).range
  have : IsModuleTopology F (Space A.G) := ⟨rfl⟩
  have : IsModuleTopology F T := isModuleTopology_submodule T
  have : IsTopologicalAddGroup T := IsModuleTopology.isTopologicalAddGroup F T
  have : LocallyCompactSpace T := locallyCompactSpace_of_finiteDimensional F T
  let : MeasurableSpace T := borel T
  let : BorelSpace T := ⟨rfl⟩
  let vol : Measure T := Measure.addHaar
  have hT := isClosed_submodule T
  let H := tangentHaar T hT vol
  let N := transport L E
  let M := meet L N
  let U := fun n => D.comp (zoom z (a n)).toLinearMap
  obtain ⟨-,ht,hb⟩ := geometry A hz hn hr M
  have hm (x : Space A.G) (hx : ∀ t ∈ T, t - x ∉ M.group) :
      H (ball M x) = 0 ∧ ∀ᶠ n in atTop, U n (ball M x) = 0 := by
    constructor
    · unfold H
      rw [tangentHaar_apply]
      have heq : (fun u : T => ball M x u.val) = fun _ => (0 : ℂ) := by
        funext u
        rw [ball_apply]
        exact ite_eq_right (hx u.val u.property)
      rw [heq, integral_zero]
    · let B := (fun y => x + y) '' (M.group : Set (Space A.G))
      have hc : IsCompact B := M.isCompact.image (continuous_const.add continuous_id)
      filter_upwards [ha.eventually (hb B hc)] with n h
      apply hs
      intro y hy
      change ball M x ((a n).val⁻¹ • (y - z)) = 0
      by_contra hne
      let v := (a n).val⁻¹ • (y - z)
      have hv : v ∈ B := Howe.coset_support M x hne
      have hvy : z + (a n).val • v = y := by
        unfold v
        rw [smul_inv_smul₀ (a n).ne_zero, add_comm, sub_add_cancel]
      obtain ⟨t,ht',hm'⟩ := h (a n).ne_zero v hv (by rw [hvy]; exact hy)
      apply hx t ht'
      have hvm : v - x ∈ M.group := by
        obtain ⟨m,hm,hmv⟩ := hv
        rw [← hmv, add_sub_cancel_left]
        exact hm
      exact (sub_add_sub_cancel t v x) ▸ M.group.add_mem hm' hvm
  have hv (x : Space A.G) (hx : x ∈ T) : H (ball M x) = H (ball M 0) ∧
      ∀ᶠ n in atTop, U n (ball M x) = U n (ball M 0) := by
    refine ⟨haar_shift T hT vol M ⟨x,hx⟩, ?_⟩
    filter_upwards [ha.eventually (ht x hx)] with n h
    obtain ⟨g,hg,hgx⟩ := h (a n).ne_zero
    exact hfix g hg.1 _ _ (zoom_shift z (a n) M (conjugation A.G g).toLinearEquiv hg.2 x hgx)
  filter_upwards [proportional L N (T : Set (Space A.G)) U H hm hv (haar_pos T hT vol M)] with n h
  have hN : H (ball N 0) = (distribHaarChar F (LinearEquiv.det e) : ℝ) * H (ball L 0) :=
    haar_transport T hT vol L E e he
  rw [hN, mul_comm _ (H _), mul_assoc] at h
  exact mul_left_cancel₀ (haar_pos T hT vol L) h

private lemma remove_top (a : ℕ → Fˣ) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    {r : ℕ} {z : Space A.G} (hz : z ≠ 0) (hn : NullDirection A.G z)
    (hr : finrank F (ad F (Space A.G) z).range = r)
    {D : Distribution (Space A.G)} (hfix : fixed A D)
    (hs : D ∈ Distribution.supportedOn (cap A r)) (L : CosetLevel (Space A.G)) (t : Fˣ) :
    ∀ᶠ n in atTop, diff (t ^ 4) ((distribHaarChar F t : ℝ) ^ (2*r)) D
      (zoom z (a n) (ball L 0)) = 0 := by
  obtain ⟨h,f,H⟩ := nullTriple A.G A.reductive z hz hn
  obtain ⟨g,hg,hgz⟩ := scale_commutator H t A.χ
  have : HasCentralRadical F (Space A.G) :=
    Lie.hasCentralRadical_of_isConnectedReductive A.G A.reductive
  have : IsKilling F (Space A.G ⧸ LieAlgebra.center F (Space A.G)) :=
    isKilling_centerQuotient (HasCentralRadical.radical_eq_center (R := F) (L := Space A.G))
  let s := t ^ 4
  let k := conjugation A.G g⁻¹
  have hk : s.val • k z = z := by
    rw [← map_smul, show s.val = t.val ^ 4 from Units.val_pow_eq_pow_val _ _, ← hgz]
    exact inv_smul_smul g z
  let E := k.toLinearEquiv.trans (LinearEquiv.smulOfUnit s)
  obtain ⟨e,he,hed⟩ := tangentDet z k s hk
  have hc := char_det t (LinearEquiv.det e) r (by
    rw [hed, hr, show s.val = t.val ^ 4 from Units.val_pow_eq_pow_val _ _])
  filter_upwards [compare A a ha hz hn hr hfix hs L (Howe.additive E) e he] with n hn'
  let u := zoom z (a n) (ball L 0)
  let v := zoom z (a n) (ball (transport L (Howe.additive E)) 0)
  have hv : D (scalarDilation s u) = D v := by
    apply hfix g hg
    intro y
    simp only [scalarDilation_apply, Units.smul_def, Units.val_inv_eq_inv_val]
    change u (s.val⁻¹ • conjugation A.G g y) = v y
    have h := zoom_transport z (a n) L (Howe.additive E) E (fun _ => rfl) hk
      (s.val⁻¹ • conjugation A.G g y)
    have hey : E (s.val⁻¹ • conjugation A.G g y) = y := by
      change s.val • k (s.val⁻¹ • conjugation A.G g y) = y
      rw [map_smul, smul_inv_smul₀ s.ne_zero]
      exact inv_smul_smul g y
    rw [hey] at h
    exact h.symm
  change D (scalarDilation s u) - ((distribHaarChar F t : ℝ) : ℂ) ^ (2*r) * D u = 0
  rw [hv, sub_eq_zero]
  rw [hc, Complex.ofReal_pow] at hn'
  exact hn'

private lemma uniform_top (a : ℕ → Fˣ) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    {r : ℕ} {D : Distribution (Space A.G)} (hfix : fixed A D)
    (hs : D ∈ Distribution.supportedOn (cap A r)) (L : CosetLevel (Space A.G)) (t : Fˣ)
    (K : Set (Space A.G)) (hc : IsCompact K)
    (hK : ∀ z ∈ K, z ≠ 0 ∧ z ∈ cap A r ∧ finrank F (ad F (Space A.G) z).range = r) :
    ∀ᶠ n in atTop, ∀ y ∈ K, diff (t ^ 4) ((distribHaarChar F t : ℝ) ^ (2*r)) D
      (zoom y (a n) (ball L 0)) = 0 := by
  let U := diff (t ^ 4) ((distribHaarChar F t : ℝ) ^ (2*r)) D
  have hu : fixed A U := diff_fixed A _ _ hfix
  have h : ∀ᶠ p : ℕ × Space A.G in atTop ×ˢ 𝓝ˢ K,
      p.2 ∈ cap A r → U (zoom p.2 (a p.1) (ball L 0)) = 0 := by
    rw [hc.prod_nhdsSet_eq_biSup]
    simp only [eventually_iSup]
    intro z hz
    obtain ⟨hne,hn,hr⟩ := hK z hz
    have h₁ := remove_top A a ha hne hn.1 hr hfix hs L t
    have h₂ := (geometry A hne hn.1 hr L).1
    filter_upwards [h₁.prod_mk h₂] with p hp hyp
    obtain ⟨g,hg,hgz⟩ := hp.2 hyp
    rw [← hgz]
    refine (hu g hg.1 (zoom z (a p.1) (ball L 0)) _ ?_).trans hp.1
    intro y
    let e := (conjugation A.G g).toLinearEquiv
    change zoom (e z) (a p.1) (ball L 0) (e y) = _
    rw [zoom_apply, zoom_apply, ← map_sub, ← map_smul]
    have he := Howe.coset_transport (Howe.additive e) L L hg.2 0 ((a p.1).val⁻¹ • (y-z))
    rw [map_zero] at he
    exact he.symm
  filter_upwards [h.curry] with n hn y hy
  exact hn.self_of_nhdsSet y hy (hK y hy).2.1

end Adjoint

section SmallCosets
variable {Y : Type} [AddCommGroup Y] [TopologicalSpace Y] [IsTopologicalAddGroup Y]

private lemma vanish_cosets {S : Set Y} {U : Distribution Y}
    (hs : U ∈ Distribution.supportedOn S) (M : CosetLevel Y) (f : SchwartzBruhat Y)
    (hf : f ∈ latticeInvariantTests M.group)
    (h : ∀ x ∈ Function.support f ∩ S, U (ball M x) = 0) : U f = 0 := by
  let b := Hecke.TestFunction.characteristic (isClopen_support f) (isCompact_support f)
  let P := Distribution.multiplyTest (⟨f, f.locallyConstant⟩ : LocallyConstant Y ℂ)
  have hbf : P b = f := by
    ext x
    change f x * b x = _
    rw [show b x = _ from characteristic_apply (isClopen_support f) (isCompact_support f) x]
    by_cases hx : f x = 0 <;> simp [Function.mem_support, hx]
  have hb : b ∈ latticeInvariantTests M.group := by
    intro t ht x
    simp only [b, characteristic_apply, Set.indicator, Function.mem_support, hf t ht x]
  have he : Submodule.span ℂ (Set.range (ball M)) = latticeInvariantTests M.group :=
    latticeCosetSpan M.group M.isOpen M.isCompact
  have hk : latticeInvariantTests M.group ≤ LinearMap.ker (U.comp P) := by
    rw [← he]
    apply Submodule.span_le.mpr
    rintro _ ⟨x,rfl⟩
    change U (P (ball M x)) = 0
    by_cases hex : ∃ y ∈ Function.support f ∩ S, y - x ∈ M.group
    · obtain ⟨y,hy,hyx⟩ := hex
      rw [← ball_eq M hyx]
      have heq : P (ball M y) = f y • ball M y := by
        ext u
        change f u * ball M y u = f y * ball M y u
        by_cases hu : u - y ∈ M.group
        · have he' := hf (u - y) hu y
          rw [add_comm, sub_add_cancel] at he'
          rw [he']
        · rw [ball_apply, ite_eq_right hu, mul_zero, mul_zero]
      rw [heq, map_smul, h y hy, smul_zero]
    · apply hs
      intro y hy
      change f y * ball M x y = 0
      by_cases hyx : y - x ∈ M.group
      · have hz : f y = 0 := Classical.byContradiction fun hn => hex ⟨y, ⟨hn,hy⟩, hyx⟩
        rw [hz, zero_mul]
      · rw [ball_apply, ite_eq_right hyx, mul_zero]
  rw [← hbf]
  exact hk hb

variable {F : Type} [Field F] [TopologicalSpace F] [IsTopologicalRing F]
  [Module F Y] [IsModuleTopology F Y] [ContinuousSMul F Y]

omit [IsModuleTopology F Y] [IsTopologicalRing F] in
private lemma small_invariance (L : CosetLevel Y) (f : SchwartzBruhat Y) :
    ∀ᶠ a : F in 𝓝 0, ∀ u ∈ L.group, ∀ x : Y, f (x + a • u) = f x := by
  have h : ∀ᶠ a : F in 𝓝 0, ∀ p ∈ Function.support f ×ˢ (L.group : Set Y),
      f (p.1 + a • p.2) = f p.1 := by
    apply ((isCompact_support f).prod L.isCompact).eventually_forall_of_forall_eventually
    intro p _
    have he := (f.locallyConstant.comp_continuous
      (continuous_snd.fst.add (continuous_fst.smul continuous_snd.snd))).eventually_eq
        ((0 : F), p)
    have he' := (f.locallyConstant.comp_continuous continuous_snd.fst).eventually_eq
        ((0 : F), p)
    filter_upwards [he,he'] with q hq hq'
    change f (q.2.1 + q.1 • q.2.2) = f (p.1 + (0 : F) • p.2) at hq
    rw [zero_smul, add_zero] at hq
    exact hq.trans hq'.symm
  filter_upwards [h] with a ha u hu x
  by_cases hx : f x = 0
  · by_cases hy : f (x + a • u) = 0
    · exact hy.trans hx.symm
    · have hh := ha (x + a • u, -u) ⟨hy, L.group.neg_mem hu⟩
      simpa only [smul_neg, add_neg_cancel_right] using hh.symm
  · exact ha (x,u) ⟨hx,hu⟩

private lemma vanish_zoom {S : Set Y} {U : Distribution Y}
    (hs : U ∈ Distribution.supportedOn S) (L : CosetLevel Y) (f : SchwartzBruhat Y)
    (a : ℕ → Fˣ) (ha : Tendsto (fun n => (a n).val) atTop (𝓝 0))
    (h : ∀ᶠ n in atTop, ∀ x ∈ Function.support f ∩ S, U (zoom x (a n) (ball L 0)) = 0) :
    U f = 0 := by
  obtain ⟨n, hn, hi⟩ := (h.and (ha.eventually (small_invariance L f))).exists
  let e : Y ≃ₜ+ Y := Howe.additive (LinearEquiv.smulOfUnit (a n))
  let M := transport L e
  apply vanish_cosets hs M f
  · rintro t ⟨u,hu,rfl⟩ x
    exact hi u hu x
  intro x hx
  have heq : ball M x = zoom x (a n) (ball L 0) := by
    ext y
    have h' := ball_transport L e 0 ((a n).val⁻¹ • (y - x))
    rw [map_zero, show e ((a n).val⁻¹ • (y - x)) = y - x from
      smul_inv_smul₀ (a n).ne_zero _] at h'
    rw [zoom_apply, ← h', ball_apply, ball_apply, sub_zero]
  rw [heq, hn x hx]

end SmallCosets

section Rank
variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (A : Datum F)

private def root (t : Fˣ) (r : ℕ) : ℂ := ((distribHaarChar F t : ℝ) : ℂ) ^ (2*r)

omit [CharZero F] in
private lemma zero_rank : finrank F (ad F (Space A.G) 0).range = 0 := by
  have had : ad F (Space A.G) 0 = 0 := by
    apply LinearMap.ext
    intro x
    exact zero_lie (L := Space A.G) x
  rw [had, LinearMap.range_zero, finrank_bot]

private lemma drop_rank (t : Fˣ) (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (r : ℕ) {D : Distribution (Space A.G)} (hfix : fixed A D)
    (hs : D ∈ Distribution.supportedOn (cap A (r+1))) :
    diff (t ^ 4) (root t (r+1)) D ∈ Distribution.supportedOn (cap A r) := by
  have : IsModuleTopology F (Space A.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Space A.G)
  have : LocallyCompactSpace (Space A.G) := locallyCompactSpace_of_finiteDimensional F (Space A.G)
  have : CompactOpenExhaustion (Space A.G) := compactOpenExhaustion_of_finiteDimensional F (Space A.G)
  obtain ⟨L,hLc,hLo,-⟩ := CompactOpenExhaustion.exists_superset {(0 : Space A.G)} isCompact_singleton
  let M : CosetLevel (Space A.G) := ⟨L,hLo,hLc⟩
  let a : ℕ → Fˣ := fun n => t ^ n
  have ha : Tendsto (fun n => (a n).val) atTop (𝓝 0) := by
    simpa only [a,Units.val_pow_eq_pow_val] using ht
  intro f hf
  apply vanish_zoom (diff_cap A _ _ _ hs) M f a ha
  apply uniform_top A a ha hfix hs M t _ ((isCompact_support f).inter_right (closed_cap A _))
  intro z hz
  have hne : ¬ finrank F (ad F (Space A.G) z).range ≤ r :=
    fun h => hz.1 (hf z ⟨hz.2.1,h⟩)
  have hle := hz.2.2
  refine ⟨?_,hz.2,by omega⟩
  rintro rfl
  rw [zero_rank A] at hne
  exact hne (Nat.zero_le _)

private lemma cap_zero {z : Space A.G} (hz : z ∈ cap A 0) : z = 0 := by
  by_contra h
  obtain ⟨w,f,H⟩ := nullTriple A.G A.reductive z h hz.1
  have hp : 0 < finrank F (ad F (Space A.G) z).range :=
    finrank_pos_iff.mpr ⟨⟨⟨w,f,H.lie_e_f⟩, 0, fun e => H.h_ne_zero (congrArg Subtype.val e)⟩⟩
  exact hp.not_ge hz.2

private def applyFactors (s : Fˣ) (cs : List ℂ) (f : SchwartzBruhat (Space A.G)) :=
  cs.foldl (fun h c => scalarDilation s h - c • h) f

private lemma annihilate (t : Fˣ) (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0))
    (r : ℕ) {D : Distribution (Space A.G)} (hfix : fixed A D)
    (hs : D ∈ Distribution.supportedOn (cap A r)) (f : SchwartzBruhat (Space A.G)) :
    D (applyFactors A (t ^ 4) ((List.range (r+1)).map (root t)) f) = 0 := by
  induction r generalizing D with
  | zero =>
    change D (scalarDilation (t ^ 4) f - root t 0 • f) = 0
    apply hs
    intro z hz
    rw [cap_zero A hz]
    simp only [Submodule.coe_sub, Pi.sub_apply,
      scalarDilation_apply, smul_zero, root, Nat.mul_zero, pow_zero, one_smul, sub_self]
  | succ r ih =>
    have hi := ih (diff_fixed A _ _ hfix) (drop_rank A t ht r hfix hs)
    let g := applyFactors A (t ^ 4) ((List.range (r+1)).map (root t)) f
    unfold applyFactors
    rw [List.range_succ, List.map_append, List.foldl_append]
    change D (scalarDilation (t ^ 4) g - root t (r+1) • g) = 0
    rw [map_sub, map_smul]
    exact hi

omit [CharZero F] in
private lemma restrict_factors (s : Fˣ) (cs : List ℂ)
    (R : SchwartzBruhat (Space A.G) →ₗ[ℂ] SchwartzBruhat A.V)
    (he : ∀ f z, R f z = f z.val) (f : SchwartzBruhat (Space A.G)) :
    R (applyFactors A s cs f) = A.differences s cs (R f) := by
  induction cs generalizing f with
  | nil => rfl
  | cons c cs ih =>
    have hR : R (scalarDilation s f) = scalarDilation s (R f) := by
      ext v
      rw [he, scalarDilation_apply, scalarDilation_apply, he]
      rfl
    change R (applyFactors A s cs (scalarDilation s f - c • f)) =
      A.differences s cs (scalarDilation s (R f) - c • R f)
    rw [ih, map_sub, map_smul, hR]

private lemma on_derived (hd : 0 < finrank F A.V) (t : Fˣ)
    (ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0)) (T : Distribution A.V)
    (hs : T ∈ Distribution.supportedOn A.cone) (hT : A.Covariant T) (f : SchwartzBruhat A.V) :
    T (A.differences (t ^ 4) ((List.range (finrank F A.V)).map (root t)) f) = 0 := by
  have : IsModuleTopology F (Space A.G) := ⟨rfl⟩
  have := IsModuleTopology.isTopologicalAddGroup F (Space A.G)
  have := t2Space_of_finiteDimensional F (Space A.G)
  have := locallyCompactSpace_of_finiteDimensional F (Space A.G)
  have : TotallyDisconnectedSpace F := LocalField.nonarchimedeanLocalFieldTotallyDisconnected F
  have : TotallyDisconnectedSpace (Space A.G) :=
    (finiteDimensionalCoordinates F (Space A.G)).toHomeomorph.isEmbedding.isTotallyDisconnected_range.mp
      (isTotallyDisconnected_of_totallyDisconnectedSpace _)
  have : HasCentralRadical F (Space A.G) :=
    Lie.hasCentralRadical_of_isConnectedReductive A.G A.reductive
  have : IsKilling F (Space A.G ⧸ LieAlgebra.center F (Space A.G)) :=
    isKilling_centerQuotient (HasCentralRadical.radical_eq_center (R := F) (L := Space A.G))
  have hc := isClosed_submodule (LieAlgebra.derivedSeries F (Space A.G) 1).toSubmodule
  let R : SchwartzBruhat (Space A.G) →ₗ[ℂ] SchwartzBruhat A.V := SchwartzBruhat.restrictClosed hc
  obtain ⟨u,hu⟩ := SchwartzBruhat.closedRestrictionSurjective (Space A.G) _ hc f
  change R u = f at hu
  let D := T.comp R
  have hfix : fixed A D := by
    intro g hg v w he
    have h := hT g (R w) (R v) (fun z => (he z.val).symm)
    rw [hg, Units.val_one, one_mul] at h
    exact h.symm
  let r := finrank F A.V - 1
  have hD : D ∈ Distribution.supportedOn (cap A r) := by
    intro v hv
    apply hs (R v)
    intro z hz
    apply hv z.val
    refine ⟨hz,?_⟩
    by_cases he : z = 0
    · subst z
      change finrank F (ad F (Space A.G) 0).range ≤ r
      rw [zero_rank A]
      exact Nat.zero_le _
    · have hlt : finrank F (ad F (Space A.G) z.val).range < finrank F A.V := rank_lt z he
      unfold r
      omega
  have h := annihilate A t ht r hfix hD u
  rw [show r+1 = finrank F A.V from Nat.sub_add_cancel hd] at h
  rw [← hu, ← restrict_factors A _ _ R (fun _ _ => rfl)]
  exact h

end Rank

end NullScaling
open NullScaling HarmonicAnalysis.UnitConjugation

/-- Dilation polynomial for covariant distributions on the derived null cone. -/
theorem adjointNullHomogeneity : AdjointNullHomogeneityStatement := by
  intro F _ _ _ _ _ A hd
  let := LocalGalois.localNormedField F
  obtain ⟨a,h₀,h₁⟩ := NormedField.exists_norm_lt_one F
  let t := Units.mk0 a (norm_pos_iff.mp h₀)
  have ht : Tendsto (fun n : ℕ => t.val ^ n) atTop (𝓝 0) :=
    tendsto_pow_atTop_nhds_zero_of_norm_lt_one h₁
  refine ⟨t ^ 4, (List.range (Module.finrank F A.V)).map (root t), ?_, ?_, on_derived A hd t ht⟩
  · rw [Units.val_pow_eq_pow_val]
    apply tendsto_pow_atTop_nhds_zero_of_norm_lt_one
    rw [norm_pow]
    exact pow_lt_one₀ (norm_nonneg _) h₁ (by decide)
  · intro c hc
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hc
    have hr' := List.mem_range.mp hr
    have hpos : 0 < (distribHaarChar F t : ℝ) := NNReal.coe_pos.mpr distribHaarChar_pos
    have hlt := distribHaarChar_lt_one_of_norm_lt_one F t h₁
    rw [map_pow, NNReal.coe_pow, root, norm_pow, Complex.norm_real, Real.norm_of_nonneg hpos.le,
      ← pow_mul, ← pow_mul]
    exact pow_lt_pow_right_of_lt_one₀ hpos hlt (by omega)

end Langlands.Stabilization.Local.WeightedPadic

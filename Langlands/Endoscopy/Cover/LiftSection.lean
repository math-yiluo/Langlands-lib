import Langlands.Endoscopy.Cover.DoubleCover
import Langlands.GroupScheme.AffinePointBaseChangeSmooth
import Langlands.GroupScheme.AffinePointTopologicalGroup
import Langlands.GroupScheme.MultiplicativePointTopology
import Mathlib.FieldTheory.Galois.Basic
import Mathlib.Topology.Algebra.Group.Neighborhood

/-! # A section of the orbit lifts continuous at the identity -/

noncomputable section

open CategoryTheory AlgebraicGeometry Langlands.GroupScheme Filter Topology
open scoped Classical CategoryTheory.MonObj

namespace Langlands.Endoscopy.Cover.CoverDatum

open TransferFactor

universe u v

section Algebra

variable {F K : Type u} [Field F] [Field K] [Algebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) (a : R) (t : Lie.AffinePoints T.toGrp F)

theorem value_galois (σ : K ≃ₐ[F] K) :
    (D.value (D.act σ a) t : K) = σ (D.value a t : K) := by
  change (pointValues F K T t (.ofAdd (D.label (D.act σ a))) : K) = _
  rw [D.galois]
  exact isRationalPoint_pointValues F K T t σ (D.label a)

theorem value_mem_fieldUnits : D.value a t ∈ D.fieldUnits a := by
  intro σ hσ
  exact (D.value_galois a t σ).symm.trans (by rw [hσ])

theorem value_inverted {σ : K ≃ₐ[F] K} (hσ : D.act σ a = D.neg a) :
    σ (D.value a t : K) = (D.value a t : K)⁻¹ := by
  rw [← D.value_galois, hσ]
  change (pointValues F K T t (.ofAdd (D.label (D.neg a))) : K) = _
  rw [D.negative, ofAdd_neg, map_inv, Units.val_inv_eq_inv_val]
  rfl

variable [FiniteDimensional F K]

/-- The reversing automorphism of a symmetric index acts nontrivially on its field. -/
theorem exists_anti_unit {σ : K ≃ₐ[F] K} (hσ : D.act σ a = D.neg a) :
    ∃ x ∈ D.fieldUnits a, σ (x : K) = -(x : K) := by
  let H := (MulAction.stabilizer (Equiv.Perm R) a).comap D.act
  have hn : σ ∉ H := fun h => D.free a (hσ.symm.trans (show D.act σ a = a from h))
  rw [← IntermediateField.fixingSubgroup_fixedField H,
    IntermediateField.mem_fixingSubgroup_iff] at hn
  push Not at hn
  obtain ⟨y, hy, hne⟩ := hn
  have hfix : ∀ s : K ≃ₐ[F] K, D.act s a = a → s y = y :=
    fun s hs => (IntermediateField.mem_fixedField_iff H y).mp hy s hs
  refine ⟨Units.mk0 (σ y - y) (sub_ne_zero.mpr hne), ?_, ?_⟩
  · intro s hs
    have hconj : D.act (σ⁻¹ * (s * σ)) a = a := by
      rw [map_mul, Equiv.Perm.mul_apply, map_inv, map_mul, Equiv.Perm.mul_apply]
      have he : D.act s (D.act σ a) = D.act σ a := by rw [hσ, D.commute, hs]
      rw [he]
      exact Equiv.symm_apply_apply _ _
    have hfix' : s (σ y) = σ y :=
      (σ.apply_symm_apply (s (σ y))).symm.trans (congrArg σ (hfix _ hconj))
    change s (σ y - y) = σ y - y
    rw [map_sub, hfix', hfix s hs]
  · have hsq : D.act (σ * σ) a = a := by
      rw [map_mul, Equiv.Perm.mul_apply, hσ, D.commute, hσ, D.invol]
    have hyy : σ (σ y) = y := hfix _ hsq
    change σ (σ y - y) = -(σ y - y)
    rw [map_sub, hyy, neg_sub]

variable [CharZero K]

theorem exists_symmetric_coordinate (ha : D.Symmetric a) :
    ∃ x ∈ D.fieldUnits a, D.orbitMap a x = D.value a t ∧
      (1 + (D.value a t : K) ≠ 0 → (x : K) = (1 + (D.value a t : K)) / 2) := by
  let σ := ha.choose
  have hσ : D.act σ a = D.neg a := ha.choose_spec
  have hi := D.value_inverted a t hσ
  have key (x : Kˣ) (h : (x : K) = D.value a t * σ (x : K)) :
      D.orbitMap a x = D.value a t := by
    rw [orbitMap, dite_eq_left ha]
    apply div_eq_iff_eq_mul.mpr
    exact Units.ext h
  by_cases h : 1 + (D.value a t : K) ≠ 0
  · let x := Units.mk0 ((1 + (D.value a t : K)) / 2) (div_ne_zero h (by norm_num))
    refine ⟨x, ?_, key x ?_, fun _ => rfl⟩
    · intro s hs
      change s ((1 + (D.value a t : K)) / 2) = _
      rw [map_div₀, map_add, map_one, D.value_mem_fieldUnits a t s hs, map_ofNat]
      rfl
    · change (1 + (D.value a t : K)) / 2 =
        D.value a t * σ ((1 + (D.value a t : K)) / 2)
      rw [map_div₀, map_add, map_one, hi, map_ofNat, ← mul_div_assoc, mul_add,
        mul_one, mul_inv_cancel₀ (D.value a t).ne_zero, add_comm]
  · obtain ⟨x, hx, hx'⟩ := D.exists_anti_unit a hσ
    refine ⟨x, hx, key x ?_, fun he => (h he).elim⟩
    have hm : (D.value a t : K) = -1 := eq_neg_of_add_eq_zero_left (add_comm _ _ |>.trans (not_ne_iff.mp h))
    rw [hm, hx', neg_mul_neg, one_mul]

end Algebra

section Topology

variable {F K : Type u} [NontriviallyNormedField F] [NormedField K] [NormedAlgebra F K]
  {T : CommGroupScheme (Spec (CommRingCat.of F))} {R : Type v} [Finite R]
  (D : CoverDatum F K T R) (a : R)

set_option maxHeartbeats 1200000 in
set_option backward.isDefEq.respectTransparency false in
theorem continuous_value [IsAffine T.toGrp.X.left] : Continuous (D.value a) := by
  let : TopologicalSpace (GroupScheme.affinePoints T.toGrp (CommAlgCat.of F K)) :=
    @affinePointsTopologicalSpace _ T.toGrp (CommAlgCat.of F K) inferInstance
  let : TopologicalSpace (((GroupScheme.baseChange (Spec.algebraMap F K)).obj T.toGrp).affinePoints
      (CommAlgCat.of K K)) :=
    @affinePointsTopologicalSpace _ ((GroupScheme.baseChange (Spec.algebraMap F K)).obj T.toGrp)
      (CommAlgCat.of K K) inferInstance
  let e := affinePointsBaseChangeContinuousMulEquiv F K K T.toGrp
  have he (t : Lie.AffinePoints T.toGrp K) :
      (Lie.affineBaseChangeEquiv F K T.toGrp K).symm t = e t := by
    apply (Lie.affineBaseChangeEquiv F K T.toGrp K).injective
    rw [MulEquiv.apply_symm_apply]
    apply Over.OverMorphism.ext
    rw [Lie.affineBaseChangeEquiv_left]
    change t.left = (affinePointsBaseChangeMulEquiv F K K T.toGrp t).left ≫
      Limits.pullback.fst T.toGrp.X.hom (Spec.algebraMap F K)
    rw [← affinePointsBaseChangeMulEquiv_symm_left, MulEquiv.symm_apply_apply]
  let m : CommAlgCat.of F F ⟶ CommAlgCat.of F K := CommAlgCat.ofHom (Algebra.ofId F K)
  have hm := GroupScheme.continuous_affinePointMap T.toGrp m (continuous_algebraMap F K)
  let A := CommAlgCat.of K K
  have ht := GroupScheme.continuous_affinePointsTarget _ A (CommGroupScheme.groupHom (D.label a))
  have hb := (isHomeomorph_affinePointsBaseChangeMulEquiv F K K T.toGrp).continuous
  have hc := (Gm.continuous_affineUnitsEquiv (CommRingCat.of K) A).comp
    (ht.comp (hb.comp hm))
  apply hc.congr
  intro t
  change _ = Lie.characterValue (D.label a) (rationalBaseChangePoint F K T t)
  rw [rationalBaseChangePoint, he]
  rfl

variable [IsAffine T.toGrp.X.left] [CharZero K] [FiniteDimensional F K]

/-- A global choice of lift for one coordinate, with controlled germ at the identity. -/
theorem exists_coordinate_section :
    ∃ x : Lie.AffinePoints T.toGrp F → Kˣ, x 1 = 1 ∧ ContinuousAt x 1 ∧
      ∀ t, x t ∈ D.fieldUnits a ∧ D.orbitMap a (x t) = D.value a t := by
  have hc := D.continuous_value a
  by_cases ha : D.Symmetric a
  · choose x hx ho hv using fun t => D.exists_symmetric_coordinate a t ha
    have hn : 1 + (D.value a 1 : K) ≠ 0 := by rw [map_one, Units.val_one]; norm_num
    refine ⟨x, Units.ext ?_, ?_, fun t => ⟨hx t, ho t⟩⟩
    · rw [hv 1 hn, map_one, Units.val_one]
      norm_num
    · apply Units.isEmbedding_val₀.isInducing.continuousAt_iff.mpr
      have hc' : ContinuousAt (fun t => 1 + (D.value a t : K)) 1 :=
        (continuous_const.add (Units.continuous_val.comp hc)).continuousAt
      apply (hc'.div_const (2 : K)).congr
      exact (hc'.eventually_ne hn).mono fun t ht => (hv t ht).symm
  · refine ⟨D.value a, map_one _, hc.continuousAt, fun t =>
      ⟨D.value_mem_fieldUnits a t, ?_⟩⟩
    rw [orbitMap, dite_eq_right ha]
    rfl

theorem exists_lift_section :
    ∃ s : Lie.AffinePoints T.toGrp F → D.lifts, s 1 = 1 ∧ ContinuousAt s 1 ∧
      Function.RightInverse s D.forgetLift := by
  choose x hx hc ho using fun O : D.Orbit => D.exists_coordinate_section O.out
  let s : Lie.AffinePoints T.toGrp F → D.lifts :=
    fun t => ⟨(t, fun O => x O t), fun O => ho O t⟩
  refine ⟨s, Subtype.ext (Prod.ext rfl (funext hx)), ?_, fun _ => rfl⟩
  apply IsInducing.subtypeVal.continuousAt_iff.mpr
  exact continuousAt_id.prodMk (continuousAt_pi.mpr hc)

/-- Forgetting the lift coordinates is an open quotient. -/
theorem isOpenQuotientMap_forgetLift : IsOpenQuotientMap D.forgetLift := by
  let : IsTopologicalGroup (Lie.AffinePoints T.toGrp F) :=
    affinePointsIsTopologicalGroup T.toGrp (CommAlgCat.of F F)
  obtain ⟨s, hs, hc, hr⟩ := D.exists_lift_section
  refine ⟨hr.surjective, continuous_fst.comp continuous_subtype_val, ?_⟩
  apply IsTopologicalGroup.isOpenMap_iff_nhds_one.mpr
  have h : Filter.map s (𝓝 1) ≤ 𝓝 (1 : D.lifts) := hs ▸ hc.tendsto
  have hm := Filter.map_mono (m := D.forgetLift) h
  rw [Filter.map_map, show D.forgetLift ∘ s = id from funext hr, Filter.map_id] at hm
  exact hm

end Topology

end Langlands.Endoscopy.Cover.CoverDatum

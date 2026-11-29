import Mathlib.Algebra.Group.Subgroup.ZPowers.Lemmas
import Mathlib.Algebra.Order.Archimedean.Basic
import Mathlib.MeasureTheory.Group.FundamentalDomain
import Mathlib.MeasureTheory.Measure.Haar.Basic
import Mathlib.Topology.Algebra.Group.Quotient
import Mathlib.Topology.LocallyConstant.Basic

/-!
# An order window for a quotient by a central cyclic subgroup

If an element has positive image `m` under a locally constant integer-valued
homomorphism, the half-open order window `[0,m)` represents each coset of its powers
exactly once. When the powers form a normal subgroup, the pushforward of a two-sided
Haar measure restricted to the window gives quotient Haar measure.
-/

noncomputable section

namespace Langlands.BaseChange

open MeasureTheory Topology
open scoped Pointwise

section Window

variable {G : Type*} [Group G] (o : G →* Multiplicative ℤ) (z : G)

/-- The half-open interval from zero to the order of `z`, pulled back along `o`. -/
def scalarOrderWindow : Set G := {g | (o g).toAdd ∈ Set.Ico 0 (o z).toAdd}

private theorem existsUnique_zpowers_mem_orderWindow (hz : 0 < (o z).toAdd) (g : G) :
    ∃! t : Subgroup.zpowers z, t.val * g ∈ scalarOrderWindow o z := by
  obtain ⟨k, hk, huniq⟩ := existsUnique_add_zsmul_mem_Ico hz (o g).toAdd (0 : ℤ)
  have horder (j : ℤ) : (o (z ^ j * g)).toAdd = (o g).toAdd + j • (o z).toAdd := by
    rw [map_mul, map_zpow, toAdd_mul, toAdd_zpow, add_comm]
  refine ⟨⟨z ^ k, Subgroup.zpow_mem_zpowers z k⟩, ?_, ?_⟩
  · change (o (z ^ k * g)).toAdd ∈ Set.Ico 0 (o z).toAdd
    simpa only [horder, zero_add] using hk
  · rintro ⟨t, ht⟩ hmem
    obtain ⟨j, rfl⟩ := Subgroup.mem_zpowers_iff.mp ht
    change (o (z ^ j * g)).toAdd ∈ Set.Ico 0 (o z).toAdd at hmem
    have hj : j = k := huniq j (by simpa only [horder, zero_add] using hmem)
    exact Subtype.ext (congrArg (z ^ ·) hj)

variable [TopologicalSpace G] [IsTopologicalGroup G]

/-- The order window is homeomorphic to the quotient by the powers of `z`. -/
def scalarOrderWindowHomeomorph [(Subgroup.zpowers z).Normal]
    (ho : IsLocallyConstant fun g => (o g).toAdd) (hz : 0 < (o z).toAdd) :
    scalarOrderWindow o z ≃ₜ G ⧸ Subgroup.zpowers z := by
  let A := Subgroup.zpowers z
  let p : G →* G ⧸ A := QuotientGroup.mk' A
  have hopen : IsOpen (scalarOrderWindow o z) := ho _
  let f : scalarOrderWindow o z → G ⧸ A := fun x => p x.val
  have hf : Function.Bijective f := by
    constructor
    · intro x y h
      change p x.val = p y.val at h
      have hp : p (x.val * y.val⁻¹) = 1 := by rw [map_mul, map_inv, h, mul_inv_cancel]
      let t : A := ⟨x.val * y.val⁻¹, (QuotientGroup.eq_one_iff _).mp hp⟩
      have ht : t.val * y.val ∈ scalarOrderWindow o z := by simp [t]
      have h1 : (1 : A).val * y.val ∈ scalarOrderWindow o z := by simp
      have ht1 : t = 1 := (existsUnique_zpowers_mem_orderWindow o z hz y.val).unique ht h1
      have he : x.val * y.val⁻¹ = 1 := congrArg Subtype.val ht1
      exact Subtype.ext (mul_inv_eq_one.mp he)
    · intro q
      obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
      obtain ⟨t, ht, -⟩ := existsUnique_zpowers_mem_orderWindow o z hz g
      refine ⟨⟨t.val * g, ht⟩, ?_⟩
      change p (t.val * g) = p g
      have hp : p t.val = 1 := (QuotientGroup.eq_one_iff _).mpr t.property
      rw [map_mul, hp, one_mul]
  exact (Equiv.ofBijective f hf).toHomeomorphOfContinuousOpen
    (QuotientGroup.continuous_mk.comp continuous_subtype_val)
    (QuotientGroup.isOpenMap_coe.comp hopen.isOpenEmbedding_subtypeVal.isOpenMap)

@[simp]
theorem scalarOrderWindowHomeomorph_apply [(Subgroup.zpowers z).Normal]
    (ho : IsLocallyConstant fun g => (o g).toAdd) (hz : 0 < (o z).toAdd)
    (g : scalarOrderWindow o z) :
    scalarOrderWindowHomeomorph o z ho hz g = QuotientGroup.mk g.val := rfl

end Window

section Measure

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [MeasurableSpace G] [BorelSpace G] (o : G →* Multiplicative ℤ) (z : G)
    [(Subgroup.zpowers z).Normal] [MeasurableSpace (G ⧸ Subgroup.zpowers z)]
    [BorelSpace (G ⧸ Subgroup.zpowers z)]

/-- Push forward the ambient measure restricted to the half-open window. -/
def scalarOrderWindowQuotientMeasure (μ : Measure G) : Measure (G ⧸ Subgroup.zpowers z) :=
  (μ.restrict (scalarOrderWindow o z)).map (QuotientGroup.mk' _)

/-- The window transfer gives left and right Haar invariance on the quotient. -/
theorem scalarOrderWindowQuotientMeasure_isHaar [T2Space G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.IsMulRightInvariant]
    (ho : IsLocallyConstant fun g => (o g).toAdd) (hz : 0 < (o z).toAdd) :
    (scalarOrderWindowQuotientMeasure o z μ).IsHaarMeasure ∧
      (scalarOrderWindowQuotientMeasure o z μ).IsMulRightInvariant := by
  let A := Subgroup.zpowers z
  let p : G →* G ⧸ A := QuotientGroup.mk' A
  let S := scalarOrderWindow o z
  let ν := scalarOrderWindowQuotientMeasure o z μ
  let e := scalarOrderWindowHomeomorph o z ho hz
  have he (s : S) : e s = p s.val := rfl
  have hp : Measurable p := QuotientGroup.continuous_mk.measurable
  have hS : IsOpen S := ho _
  have : Countable A := inferInstanceAs (Countable (Subgroup.zpowers z))
  have : SMulInvariantMeasure A G μ := ⟨fun a s _ => measure_preimage_mul μ a.val s⟩
  have hD : ∀ a : G, IsFundamentalDomain A {g | g * a ∈ S} μ := by
    intro a
    apply IsFundamentalDomain.mk'
      ((hS.preimage (continuous_mul_const a)).measurableSet.nullMeasurableSet)
    intro g
    change ∃! t : A, (t.val * g) * a ∈ S
    simpa only [mul_assoc] using
      existsUnique_zpowers_mem_orderWindow o z hz (g * a)
  have hDS : IsFundamentalDomain A S μ := by simpa using hD 1
  have hmeas (B : Set (G ⧸ A)) (hB : MeasurableSet B) :
      ν B = μ (p ⁻¹' B ∩ S) := by
    exact (Measure.map_apply hp hB).trans (Measure.restrict_apply (hp hB))
  have htranslate (a : G) (B : Set (G ⧸ A)) (hB : MeasurableSet B) :
      ν ((fun q => q * p a) ⁻¹' B) = ν B ∧
        ν ((fun q => p a * q) ⁻¹' B) = ν B := by
    let T := {g | g * a⁻¹ ∈ S}
    have hT (g : G) : g * a ∈ T ↔ g ∈ S := by simp [T, mul_assoc]
    have hleft (g : G) : a * g ∈ T ↔ g ∈ S := by
      have hconj : o (a * g * a⁻¹) = o g := by
        rw [map_mul, map_mul, map_inv, mul_comm (o a), mul_assoc, mul_inv_cancel, mul_one]
      change (o (a * g * a⁻¹)).toAdd ∈ Set.Ico 0 (o z).toAdd ↔ _
      rw [hconj]
      rfl
    have hμST : μ (p ⁻¹' B ∩ S) = μ (p ⁻¹' B ∩ T) :=
      hDS.measure_set_eq (hD a⁻¹) (hp hB) (fun t => by
        ext g
        have ht : p t.val = 1 := (QuotientGroup.eq_one_iff _).mpr t.property
        change p (t.val * g) ∈ B ↔ p g ∈ B
        rw [map_mul, ht, one_mul])
    have hR : p ⁻¹' ((fun q => q * p a) ⁻¹' B) ∩ S =
        (fun g => g * a) ⁻¹' (p ⁻¹' B ∩ T) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_inter_iff, map_mul, hT]
    have hL : p ⁻¹' ((fun q => p a * q) ⁻¹' B) ∩ S =
        (fun g => a * g) ⁻¹' (p ⁻¹' B ∩ T) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_inter_iff, map_mul, hleft]
    exact ⟨by rw [hmeas _ (measurable_mul_const _ hB), hmeas _ hB, hR,
        measure_preimage_mul_right, hμST],
      by rw [hmeas _ (measurable_const_mul _ hB), hmeas _ hB, hL,
        measure_preimage_mul, hμST]⟩
  have hleft : ν.IsMulLeftInvariant := ⟨fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    ext B hB
    rw [Measure.map_apply (measurable_const_mul _) hB]
    exact (htranslate a B hB).2⟩
  have hright : ν.IsMulRightInvariant := ⟨fun q => by
    obtain ⟨a, rfl⟩ := QuotientGroup.mk_surjective q
    ext B hB
    rw [Measure.map_apply (measurable_mul_const _) hB]
    exact (htranslate a B hB).1⟩
  have hpre (B : Set (G ⧸ A)) :
      p ⁻¹' B ∩ S = (Subtype.val : S → G) '' (e.symm '' B) := by
    ext g
    constructor
    · rintro ⟨hg, hs⟩
      exact ⟨⟨g, hs⟩, ⟨p g, hg, e.symm_apply_apply ⟨g, hs⟩⟩, rfl⟩
    · rintro ⟨g, ⟨q, hq, rfl⟩, rfl⟩
      refine ⟨?_, (e.symm q).property⟩
      change p (e.symm q).val ∈ B
      rwa [← he, e.apply_symm_apply]
  refine ⟨{ toIsMulLeftInvariant := hleft
            lt_top_of_isCompact := ?_
            open_pos := ?_ }, hright⟩
  · intro B hB
    have : T2Space (G ⧸ A) := e.t2Space
    rw [hmeas _ hB.isClosed.measurableSet, hpre]
    exact ((hB.image e.symm.continuous).image continuous_subtype_val).measure_lt_top
  · intro B hB hBne
    rw [hmeas _ hB.measurableSet]
    have hpcont : Continuous p := QuotientGroup.continuous_mk
    refine (((hB.preimage hpcont).inter hS).measure_pos μ ?_).ne'
    obtain ⟨q, hq⟩ := hBne
    refine ⟨(e.symm q).val, ?_, (e.symm q).property⟩
    change p (e.symm q).val ∈ B
    rwa [← he, e.apply_symm_apply]

end Measure

end Langlands.BaseChange

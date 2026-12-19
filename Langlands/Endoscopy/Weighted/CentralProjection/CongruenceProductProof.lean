import Langlands.Endoscopy.Weighted.CentralProjection.CongruenceProduct
import Langlands.Endoscopy.Weighted.CentralProjection.ResidueCountProof

/-! # Computing hyperspecial volumes on the product chart -/

noncomputable section

open MeasureTheory MeasureTheory.Measure Topology
open scoped ENNReal

namespace Langlands.Endoscopy.Weighted.CentralProjection

universe u v w x

variable {R : Type u} [CommRing R] {I : Ideal R} {G : Type v} [Group G] [TopologicalSpace G]
  {D : Type*} [Group D]

theorem SmoothReduction.first_le (g : SmoothReduction I G D) : g.first ≤ g.integral := by
  intro t ht
  obtain ⟨h, _⟩ := (g.mem_first t).mp ht
  exact h

theorem SmoothReduction.compact_first [IsTopologicalGroup G] (g : SmoothReduction I G D) :
    IsCompact (g.first : Set G) :=
  g.compact.of_isClosed_subset g.first.isClosed g.first_le

variable [IsAdicComplete I R]

include I in
private lemma separated : (⨅ n : ℕ, I ^ n) = ⊥ := by
  have h := (inferInstance : IsHausdorff I R).iInf_pow_smul
  change (⨅ n : ℕ, I ^ n * (⊤ : Ideal R)) = ⊥ at h
  simpa only [Ideal.mul_top] using h

theorem SmoothReduction.red_surjective (g : SmoothReduction I G D) : Function.Surjective g.red := by
  obtain ⟨A, _, _, _, e, d, hd⟩ := g.coordinates
  intro a
  obtain ⟨b, hb⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete (d a)
  refine ⟨e.symm b, d.injective ?_⟩
  rw [hd, Equiv.apply_symm_apply, hb]

section Fibers

variable {Z : Type w} {H : Type x} [Group Z] [Group H] [TopologicalSpace Z] [TopologicalSpace H]
  {D E F : Type u} [Group D] [Group E] [Group F]
  {g : SmoothReduction I G D} {z : SmoothReduction I Z E} {h : SmoothReduction I H F}
  {f : Z × H →* G}

private theorem unique_pair (hf : EtaleProductFibers I g z h f) {t : G} (ht : t ∈ g.first) :
    ∃! p : Z × H, (p.1 ∈ z.first ∧ p.2 ∈ h.first) ∧ f p = t := by
  obtain ⟨B, _, _, _, e, b, hb⟩ := hf.2 t ht
  obtain ⟨a, ha⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete b
  refine ⟨(e.symm a).val, ⟨(hb _).mp ?_, (e.symm a).property.2.2⟩, ?_⟩
  · rw [Equiv.apply_symm_apply, ha]
  · rintro q ⟨hq, hqt⟩
    let p : {p : Z × H // p.1 ∈ z.integral ∧ p.2 ∈ h.integral ∧ f p = t} :=
      ⟨q, z.first_le hq.1, h.first_le hq.2, hqt⟩
    have hp : e p = a := by
      apply Algebra.FormallyUnramified.ext_of_iInf I separated
      exact AlgHom.congr_fun (((hb p).mpr hq).trans ha.symm)
    exact congrArg Subtype.val (e.eq_symm_apply.mpr hp)

theorem EtaleProductFibers.bijOn (hf : EtaleProductFibers I g z h f) :
    Set.BijOn f ((z.first : Set Z) ×ˢ (h.first : Set H)) g.first := by
  refine ⟨fun p hp => hf.1 _ hp.1 _ hp.2, ?_, ?_⟩
  · intro p hp q hq eq
    exact (unique_pair hf (hf.1 _ hq.1 _ hq.2)).unique ⟨hp, eq⟩ ⟨hq, rfl⟩
  · intro t ht
    obtain ⟨p, hp, _⟩ := unique_pair hf ht
    exact ⟨p, hp⟩

end Fibers

section Volume

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
  [SecondCountableTopology G]

omit [T2Space G] [SecondCountableTopology G] in
private theorem index_volume {P : Type*} [Group P] [TopologicalSpace P] [IsTopologicalGroup P]
    [MeasurableSpace P] [BorelSpace P] [SecondCountableTopology P] [CompactSpace P]
    (μ : Measure G) [IsMulLeftInvariant μ] (f : P →* G) (hf : IsOpenEmbedding f)
    (L : Subgroup P) (hL : IsOpen (L : Set P)) :
    (L.index : ℝ≥0∞) * μ (f '' (L : Set P)) = μ (Set.range f) := by
  have := L.quotient_finite_of_isOpen hL
  have := Subgroup.finiteIndex_of_finite_quotient (H := L)
  have := IsMulLeftInvariant.comap μ (f := f) hf.measurableEmbedding
  have hm := MeasureTheory.Subgroup.index_mul_measure L hL.measurableSet (μ.comap f)
  rwa [hf.measurableEmbedding.comap_apply, hf.measurableEmbedding.comap_apply,
    Set.image_univ] at hm

omit [T2Space G] in
theorem SmoothReduction.first_volume (g : SmoothReduction I G D) (μ : Measure G)
    [IsMulLeftInvariant μ] : (Nat.card D : ℝ≥0∞) * μ g.first = μ g.integral := by
  let P := g.integral.toSubgroup
  have : CompactSpace P := isCompact_iff_compactSpace.mp g.compact
  have : SecondCountableTopology P := IsInducing.subtypeVal.secondCountableTopology
  have h : (g.red.ker : Set P) = P.subtype ⁻¹' (g.first : Set G) := by
    ext x
    change g.red x = 1 ↔ x.val ∈ g.first
    rw [g.mem_first]
    exact ⟨fun hx => ⟨x.property, hx⟩, fun ⟨_, hx⟩ => hx⟩
  have hop : IsOpen (g.red.ker : Set P) := h.symm ▸ g.first.isOpen.preimage continuous_subtype_val
  have hset : P.subtype '' (g.red.ker : Set P) = (g.first : Set G) := by
    rw [h, Set.image_preimage_eq_of_subset]
    intro x hx
    exact ⟨⟨x, g.first_le hx⟩, rfl⟩
  have hm := index_volume μ P.subtype g.integral.isOpen.isOpenEmbedding_subtypeVal g.red.ker hop
  rw [Subgroup.index_ker, MonoidHom.range_eq_top.mpr g.red_surjective, Subgroup.card_top, hset,
    show Set.range P.subtype = (P : Set G) from congrArg SetLike.coe P.range_subtype] at hm
  exact hm

end Volume

section Small

variable [IsTopologicalGroup G] [T2Space G] [MeasurableSpace G] [BorelSpace G]
    {A : Type*} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]

private theorem small_volume (μ : Measure G) (ν : Measure A)
    [IsMulLeftInvariant μ] [IsMulLeftInvariant ν]
    (P L : Subgroup A) (K : OpenSubgroup G) (hP : IsOpen (P : Set A)) (cP : IsCompact (P : Set A))
    (hL : IsOpen (L : Set A)) (le : L ≤ P) (f : A →* G) (hf : Continuous f)
    (hb : Set.BijOn f P K) (hm : μ K = ν P) :
    IsOpen (f '' (L : Set A)) ∧ IsCompact (f '' (L : Set A)) ∧ μ (f '' (L : Set A)) = ν L := by
  let e := f.comp P.subtype
  let J := L.subgroupOf P
  have : CompactSpace P := isCompact_iff_compactSpace.mp cP
  have : SecondCountableTopology P := IsInducing.subtypeVal.secondCountableTopology
  have pr : Set.range P.subtype = (P : Set A) := congrArg SetLike.coe P.range_subtype
  have er : Set.range e = (K : Set G) := by
    change Set.range (f ∘ P.subtype) = _
    rw [Set.range_comp, pr, hb.image_eq]
  have he : IsOpenEmbedding e := by
    refine ⟨(Continuous.isClosedEmbedding (f := e) (hf.comp continuous_subtype_val)
      ?_).isEmbedding, er.symm ▸ K.isOpen⟩
    exact fun x y eq => Subtype.ext (hb.2.1 x.property y.property eq)
  have hJ : IsOpen (J : Set P) := hL.preimage continuous_subtype_val
  have pi : P.subtype '' (J : Set P) = (L : Set A) := by
    ext a
    exact ⟨fun ⟨x, hx, heq⟩ => heq ▸ (show P.subtype x ∈ L from hx),
      fun ha => ⟨⟨a, le ha⟩, ha, rfl⟩⟩
  have ei : e '' (J : Set P) = f '' (L : Set A) := by
    change (f ∘ P.subtype) '' _ = _
    rw [Set.image_comp, pi]
  refine ⟨ei ▸ he.isOpenMap _ hJ,
    (cP.of_isClosed_subset (L.isClosed_of_isOpen hL) le).image hf, ?_⟩
  have := J.quotient_finite_of_isOpen hJ
  have hn : (J.index : ℝ≥0∞) ≠ 0 := Nat.cast_ne_zero.mpr Subgroup.index_ne_zero_of_finite
  apply (ENNReal.mul_right_inj hn (ENNReal.natCast_ne_top _)).mp
  have h₁ := index_volume μ e he J hJ
  have h₂ := index_volume ν P.subtype hP.isOpenEmbedding_subtypeVal J hJ
  rw [ei, er] at h₁
  rw [pi, pr] at h₂
  exact h₁.trans (hm.trans h₂.symm)

end Small

open scoped CategoryTheory.MonObj

/-- Reduction to the first congruence subgroups followed by subdivision there. -/
theorem congruenceProduct : CongruenceProductStatement.{u,v,w,x} := by
  intro R _ I _ k K _ _ _ _ _ G₀ Z₀ H₀ _ _ _ _ _ _ _ iso G Z H _ _ _
    _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ g z h dg dz dh _ _ _ _ _ hg hz hh f hf ef
  have hc := residueCount k K G₀ Z₀ H₀ iso
  have hg' := (g.first_volume dg).trans hg
  have hz' := (z.first_volume dz).trans hz
  have hh' := (h.first_volume dh).trans hh
  have hm : dg g.first = dz z.first * dh h.first := by
    by_cases he : (Nat.card (GroupScheme.Lie.AffinePoints G₀ k) : ℝ≥0∞) = 0
    · rw [he, zero_mul] at hg'
      exact (zero_ne_one hg').elim
    apply (ENNReal.mul_right_inj he (ENNReal.natCast_ne_top _)).mp
    rw [hg', hc, Nat.cast_mul, mul_mul_mul_comm, hz', hh', one_mul]
  have hb := ef.bijOn
  refine ⟨hb, ?_⟩
  intro U V hu hv
  exact small_volume dg (dz.prod dh) (z.first.toSubgroup.prod h.first.toSubgroup)
    (U.toSubgroup.prod V.toSubgroup) g.first (z.first.isOpen.prod h.first.isOpen)
    (z.compact_first.prod h.compact_first) (U.isOpen.prod V.isOpen)
    (fun _ hp => ⟨hu hp.1, hv hp.2⟩) f hf hb (hm.trans (Measure.prod_prod _ _).symm) |>.imp_right
      (fun h => ⟨h.1, h.2.trans (Measure.prod_prod _ _)⟩)

end Langlands.Endoscopy.Weighted.CentralProjection

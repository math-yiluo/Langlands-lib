import Langlands.BaseChange.Unitary.SimilitudePrincipalSeries
import Langlands.Representation.Aubert.General.Parabolic
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Normalized Haar measures on closed subgroups and their product decompositions

For a compact open subgroup `K` of a locally compact group `G` and a closed subgroup `H`,
`levelHaarOn K H hH` is the Haar measure on `H` (with its Borel structure
`subgroupMeasurableSpace`) giving `H ∩ K` volume one (`levelHaarOn_level`).

When `G` is nonarchimedean and the inner automorphisms of `H` have Haar modulus one
(`Aubert.General.IsUnimodularModulus`), this measure is invariant under right translations
(`levelHaarOn_map_mul_right`) and, for second countable `G`, under inversion
(`levelHaarOn_map_inv`).

`map_prod_levelHaarOn`: if `A`, `C`, `H` are closed subgroups with `C` and `H` unimodular and
`e : A × C ≃ₜ H` is the map `(a, c) ↦ s a s⁻¹ c` for some `s ∈ G`, with `e(a, c) ∈ K` exactly
when `a ∈ K` and `c ∈ K`, then `e` carries the product of the normalized measures of `A` and
`C` to the normalized measure of `H`.
-/

noncomputable section

open MeasureTheory Topology

namespace Langlands.BaseChange.Unitary

open Langlands.Shimura (CompactOpenLevel)

universe u

namespace PrincipalSeries

/-- The Borel structure of a subgroup. -/
abbrev subgroupMeasurableSpace {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    MeasurableSpace H :=
  borel H

attribute [local instance] subgroupMeasurableSpace

instance subgroupBorelSpace {G : Type u} [Group G] [TopologicalSpace G] (H : Subgroup G) :
    BorelSpace H :=
  ⟨rfl⟩

section Basic

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G]

/-- The Haar measure of a closed subgroup giving its intersection with a compact open
subgroup `K` of `G` volume one. -/
def levelHaarOn (K : CompactOpenLevel G) (H : Subgroup G) (hH : IsClosed (H : Set G)) :
    Measure H :=
  haveI : LocallyCompactSpace H :=
    (show IsClosedEmbedding (Subtype.val : H → G) from
      ⟨IsEmbedding.subtypeVal, by simpa using hH⟩).locallyCompactSpace
  BorelData.compactOpenHaar (BorelData.restrictLevel K H hH)

variable (K : CompactOpenLevel G) {H : Subgroup G}

omit [IsTopologicalGroup G] in
theorem locallyCompactSpace_of_isClosed (hH : IsClosed (H : Set G)) :
    LocallyCompactSpace H :=
  (show IsClosedEmbedding (Subtype.val : H → G) from
      ⟨IsEmbedding.subtypeVal, by simpa using hH⟩).locallyCompactSpace

instance isHaarMeasure_levelHaarOn (hH : IsClosed (H : Set G)) :
    (levelHaarOn K H hH).IsHaarMeasure := by
  have := locallyCompactSpace_of_isClosed hH
  unfold levelHaarOn BorelData.compactOpenHaar
  infer_instance

instance regular_levelHaarOn (hH : IsClosed (H : Set G)) : (levelHaarOn K H hH).Regular := by
  have := locallyCompactSpace_of_isClosed hH
  unfold levelHaarOn BorelData.compactOpenHaar
  infer_instance

/-- The level subgroup of `H` has volume one. -/
theorem levelHaarOn_level (hH : IsClosed (H : Set G)) :
    levelHaarOn K H hH {h : H | (h : G) ∈ K.subgroup} = 1 := by
  have := locallyCompactSpace_of_isClosed hH
  unfold levelHaarOn BorelData.compactOpenHaar
  exact Measure.haarMeasure_self

omit [IsTopologicalGroup G] [LocallyCompactSpace G] in
theorem measurableSet_level : MeasurableSet {h : H | (h : G) ∈ K.subgroup} :=
  (K.openSubgroup.isOpen.preimage continuous_subtype_val).measurableSet

end Basic

section Nonarchimedean

variable {G : Type u} [Group G] [TopologicalSpace G] [NonarchimedeanGroup G]
  [LocallyCompactSpace G] (K : CompactOpenLevel G) {H : Subgroup G}

/-- A unimodular closed subgroup: right translations preserve the normalized Haar measure. -/
theorem levelHaarOn_map_mul_right (hH : IsClosed (H : Set G))
    (hU : Aubert.General.IsUnimodularModulus H hH) (h : H) :
    (levelHaarOn K H hH).map (· * h) = levelHaarOn K H hH := by
  have := locallyCompactSpace_of_isClosed hH
  set μ := levelHaarOn K H hH
  have hconj : ∀ x : H, μ.map (HaarModulus.normalizerConj H ⟨x, Subgroup.le_normalizer x.2⟩) =
      μ := by
    intro x
    have h1 := HaarModulus.normalizerCharacter_smul_map H ⟨x, Subgroup.le_normalizer x.2⟩ μ
    have h2 : HaarModulus.normalizerCharacter H ⟨x, Subgroup.le_normalizer x.2⟩ = 1 := hU x
    rw [h2] at h1
    simpa using h1
  have he : (· * h) = (HaarModulus.normalizerConj H ⟨(h⁻¹ : H), Subgroup.le_normalizer h⁻¹.2⟩) ∘
      (h * ·) := by
    funext x
    apply Subtype.ext
    simp [HaarModulus.normalizerConj_apply, mul_assoc]
  rw [he, ← Measure.map_map _ (measurable_const_mul h)]
  · rw [map_mul_left_eq_self]
    exact hconj h⁻¹
  · exact (HaarModulus.normalizerConj H _).continuous.measurable

instance isMulRightInvariant_levelHaarOn (hH : IsClosed (H : Set G))
    [Fact (Aubert.General.IsUnimodularModulus H hH)] :
    (levelHaarOn K H hH).IsMulRightInvariant :=
  ⟨fun h => levelHaarOn_map_mul_right K hH (Fact.out) h⟩

/-- A unimodular closed subgroup: inversion preserves the normalized Haar measure. -/
theorem levelHaarOn_map_inv [SecondCountableTopology G]
    (hH : IsClosed (H : Set G)) (hU : Aubert.General.IsUnimodularModulus H hH) :
    (levelHaarOn K H hH).map (·⁻¹) = levelHaarOn K H hH := by
  have := locallyCompactSpace_of_isClosed hH
  have : Fact (Aubert.General.IsUnimodularModulus H hH) := ⟨hU⟩
  set μ := levelHaarOn K H hH
  have hinv : μ.inv = μ.map (·⁻¹) := rfl
  have : μ.inv.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    rw [hinv, Measure.map_map (measurable_const_mul g) measurable_inv]
    have : ((g * ·) ∘ (·⁻¹) : H → H) = (·⁻¹) ∘ (· * g⁻¹) := by
      funext x; simp
    rw [this, ← Measure.map_map measurable_inv (measurable_mul_const _),
      map_mul_right_eq_self]
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have hsmul := Measure.isMulLeftInvariant_eq_smul μ.inv μ
  have hμ : μ {h : H | (h : G) ∈ K.subgroup} = 1 := levelHaarOn_level K hH
  have hval : μ.inv {h : H | (h : G) ∈ K.subgroup} = 1 := by
    rw [Measure.inv_apply]
    have : {h : H | (h : G) ∈ K.subgroup}⁻¹ = {h : H | (h : G) ∈ K.subgroup} := by
      ext x; simp
    rw [this, hμ]
  have hc : Measure.haarScalarFactor μ.inv μ = 1 := by
    have := congrArg (fun ν : Measure H => ν {h : H | (h : G) ∈ K.subgroup}) hsmul
    rw [Measure.smul_apply, hval, hμ, ENNReal.smul_def, smul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  rw [← hinv, hsmul, hc, one_smul]

/-- Product decomposition of normalized Haar measures. Let `H`, `A`, `C` be closed subgroups
with `H` and `C` unimodular and let `e : A × C ≃ₜ H` be the homeomorphism
`(a, c) ↦ s a s⁻¹ c` for some `s : G`, matching the level subgroups. Then `e` carries the
product of the normalized Haar measures of `A` and `C` to that of `H`. -/
theorem map_prod_levelHaarOn [SecondCountableTopology G]
    {A C : Subgroup G} (hH : IsClosed (H : Set G)) (hA : IsClosed (A : Set G))
    (hC : IsClosed (C : Set G)) (hUH : Aubert.General.IsUnimodularModulus H hH)
    (hUC : Aubert.General.IsUnimodularModulus C hC) (s : G) (e : A × C ≃ₜ H)
    (he : ∀ p : A × C, (e p : G) = s * p.1 * s⁻¹ * p.2)
    (hK : ∀ p : A × C,
      (e p : G) ∈ K.subgroup ↔ ((p.1 : G) ∈ K.subgroup ∧ (p.2 : G) ∈ K.subgroup)) :
    ((levelHaarOn K A hA).prod (levelHaarOn K C hC)).map e = levelHaarOn K H hH := by
  have := locallyCompactSpace_of_isClosed hH
  have := locallyCompactSpace_of_isClosed hA
  have := locallyCompactSpace_of_isClosed hC
  have : SecondCountableTopology H := TopologicalSpace.Subtype.secondCountableTopology (H : Set G)
  have : SecondCountableTopology A := TopologicalSpace.Subtype.secondCountableTopology (A : Set G)
  have : SecondCountableTopology C := TopologicalSpace.Subtype.secondCountableTopology (C : Set G)
  have : Fact (Aubert.General.IsUnimodularModulus H hH) := ⟨hUH⟩
  let f : A × C ≃ₜ H := ((Homeomorph.refl A).prodCongr (Homeomorph.inv C)).trans e
  have hf : ∀ p : A × C, (f p : G) = s * p.1 * s⁻¹ * (p.2 : G)⁻¹ := fun p => by
    simp [f, he]
  have ha' : ∀ a : A, (e (a, 1) : G) = s * a * s⁻¹ := fun a => by simp [he]
  have hc' : ∀ c : C, (e (1, c) : G) = c := fun c => by simp [he]
  let ν : Measure (A × C) := (levelHaarOn K H hH).map f.symm
  have hleft : ν.IsMulLeftInvariant := by
    refine ⟨fun g => ?_⟩
    have hcomp : ((g * ·) ∘ f.symm : H → A × C) =
        f.symm ∘ (· * e (1, g.2⁻¹)) ∘ (e (g.1, 1) * ·) := by
      funext h
      obtain ⟨p, rfl⟩ := f.surjective h
      simp only [Function.comp_apply, Homeomorph.symm_apply_apply]
      rw [eq_comm, Homeomorph.symm_apply_eq]
      apply Subtype.ext
      simp only [Subgroup.coe_mul, hf, ha', hc', Prod.fst_mul, Prod.snd_mul, Subgroup.coe_inv]
      group
    change Measure.map (g * ·) (Measure.map f.symm (levelHaarOn K H hH)) = _
    rw [Measure.map_map (measurable_const_mul g) f.symm.measurable, hcomp,
      ← Measure.map_map f.symm.measurable
        ((measurable_mul_const _).comp (measurable_const_mul _)),
      ← Measure.map_map (measurable_mul_const _) (measurable_const_mul _),
      map_mul_left_eq_self, map_mul_right_eq_self]
  have hfin : IsFiniteMeasureOnCompacts ν :=
    Measure.IsFiniteMeasureOnCompacts.map _ f.symm
  have hsmul := Measure.isMulLeftInvariant_eq_smul ν ((levelHaarOn K A hA).prod
    (levelHaarOn K C hC))
  let S : Set (A × C) := {a : A | (a : G) ∈ K.subgroup} ×ˢ {c : C | (c : G) ∈ K.subgroup}
  have hS : MeasurableSet S :=
    (measurableSet_level K (H := A)).prod (measurableSet_level K (H := C))
  have hpre : f.symm ⁻¹' S = {h : H | (h : G) ∈ K.subgroup} := by
    ext h
    obtain ⟨p, rfl⟩ := f.surjective h
    simp only [Set.mem_preimage, Homeomorph.symm_apply_apply, S, Set.mem_prod, Set.mem_ofPred_eq]
    rw [show (f p : G) = e (p.1, p.2⁻¹) from rfl, hK]
    simp
  have hνS : ν S = 1 := by
    change Measure.map f.symm (levelHaarOn K H hH) S = 1
    rw [Measure.map_apply f.symm.measurable hS, hpre, levelHaarOn_level K hH]
  have hPS : ((levelHaarOn K A hA).prod (levelHaarOn K C hC)) S = 1 := by
    rw [Measure.prod_prod, levelHaarOn_level K hA, levelHaarOn_level K hC, mul_one]
  have hc : Measure.haarScalarFactor ν ((levelHaarOn K A hA).prod (levelHaarOn K C hC)) = 1 := by
    have := congrArg (fun m : Measure (A × C) => m S) hsmul
    rw [Measure.smul_apply, hνS, hPS, ENNReal.smul_def, smul_eq_mul, mul_one] at this
    exact_mod_cast this.symm
  have hν : ν = (levelHaarOn K A hA).prod (levelHaarOn K C hC) := by
    rw [hsmul, hc, one_smul]
  have hμH : levelHaarOn K H hH = ν.map f := by
    change _ = Measure.map f (Measure.map f.symm (levelHaarOn K H hH))
    rw [Measure.map_map f.measurable f.symm.measurable, Homeomorph.self_comp_symm,
      Measure.map_id]
  have hfe : (f : A × C → H) = e ∘ Prod.map id (·⁻¹) := by funext p; rfl
  rw [hμH, hν, hfe, ← Measure.map_map e.measurable (measurable_id.prodMap measurable_inv),
    ← Measure.map_prod_map _ _ measurable_id measurable_inv, Measure.map_id,
    levelHaarOn_map_inv K hC hUC]

end Nonarchimedean

end PrincipalSeries

end Langlands.BaseChange.Unitary

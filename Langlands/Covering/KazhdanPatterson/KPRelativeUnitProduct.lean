import Langlands.Covering.KazhdanPatterson.KPRelativeUnitComparison
import Langlands.Group.OpenHomLeftQuotient
import Langlands.TraceFormula.PiQuotientMeasure

/-! # Transport and finite products for weighted unit comparisons -/

noncomputable section

namespace Langlands.KazhdanPatterson

open MeasureTheory QuotientIntegration
attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace
open scoped Classical

section Transport

variable {M N : Type*} [Group M] [Group N]

/-- The weighted characteristic function evaluated on a conjugate. -/
def relativeUnitOrbitValue (J : Subgroup M) (u : M) (ω : M →* ℂˣ) (x : M) : ℂ :=
  (ω x : ℂ) * (if x⁻¹ * u * x ∈ J then 1 else 0)

private theorem orbitValue_out (J C : Subgroup M) (u : M) (ω : M →* ℂˣ)
    (hc : C = Subgroup.centralizer {u}) (hω : ∀ x ∈ C, ω x = 1) (x : M) :
    relativeUnitOrbitValue J u ω (leftQuotientMap C x).out = relativeUnitOrbitValue J u ω x := by
  let y := (leftQuotientMap C x).out
  have hy : y * x⁻¹ ∈ C := by
    apply QuotientGroup.rightRel_apply.mp
    exact Quotient.exact (Quotient.out_eq (leftQuotientMap C x)).symm
  suffices ∀ z ∈ C, relativeUnitOrbitValue J u ω (z * x) = relativeUnitOrbitValue J u ω x by
    simpa only [mul_assoc, inv_mul_cancel, mul_one] using this (y * x⁻¹) hy
  intro z hz
  have hz' := hω z hz
  rw [hc, Subgroup.mem_centralizer_singleton_iff] at hz
  unfold relativeUnitOrbitValue
  rw [map_mul, hz', one_mul, mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc u, ← hz,
    mul_assoc, inv_mul_cancel_left, ← mul_assoc]

variable [TopologicalSpace M] [TopologicalSpace N] [IsTopologicalGroup M] [IsTopologicalGroup N]

private theorem comparison_iff (J : Subgroup M) (g u : M) (ω : M →* ℂˣ) (a b : ℂ) :
    RelativeUnitComparison J g u ω a b ↔
    ∀ C : Subgroup M, C = Subgroup.centralizer {g} → C = Subgroup.centralizer {u} →
      (∀ x ∈ C, ω x = 1) → ∀ ν : Measure (LeftQuotient C), ν.Regular →
      (∀ m : M, MeasurePreserving (rightTranslate C m) ν ν) →
      a * (∫ q, relativeUnitOrbitValue J u ω q.out ∂ν) =
        b * (∫ q, relativeUnitOrbitValue J g 1 q.out ∂ν) := by
  simp only [RelativeUnitComparison, relativeUnitOrbitValue, MonoidHom.one_apply, Units.val_one,
    one_mul]

omit [IsTopologicalGroup M] [IsTopologicalGroup N] in
private theorem centralizer_comap (e : M ≃ₜ* N) (g : M) :
    (Subgroup.centralizer {g}).comap e.symm.toMonoidHom = Subgroup.centralizer {e g} := by
  ext y
  rw [Subgroup.mem_comap, Subgroup.mem_centralizer_singleton_iff,
    Subgroup.mem_centralizer_singleton_iff, ← e.symm.injective.eq_iff (a := y * e g)]
  simp only [map_mul, e.symm_apply_apply]
  rfl

/-- Pull a comparison back through a topological group isomorphism identifying
both the test subgroups and the characters. -/
theorem RelativeUnitComparison.of_equiv {J : Subgroup M} {K : Subgroup N} {g u : M}
    {ω : M →* ℂˣ} {χ : N →* ℂˣ} {a b : ℂ} (e : M ≃ₜ* N)
    (hJ : ∀ x, x ∈ J ↔ e x ∈ K) (hχ : ∀ x, ω x = χ (e x))
    (h : RelativeUnitComparison K (e g) (e u) χ a b) : RelativeUnitComparison J g u ω a b := by
  rw [comparison_iff] at h ⊢
  intro C hg hu hw ν hν hr
  let D := C.comap e.symm.toMonoidHom
  have hd : C = D.comap e.toMonoidHom := by
    ext x
    change x ∈ C ↔ e.symm (e x) ∈ C
    rw [e.symm_apply_apply]
  let E := leftQuotientHomeomorphOfOpenHom e.toMonoidHom C D hd e.continuous
    e.toHomeomorph.isOpenMap (fun y => by
      refine ⟨e.symm y, ?_⟩
      change y * (e (e.symm y))⁻¹ ∈ D
      rw [e.apply_symm_apply, mul_inv_cancel]
      exact D.one_mem)
  have he (x : M) : E (Quotient.mk _ x) = Quotient.mk _ (e x) := rfl
  have hdg : D = Subgroup.centralizer {e g} := by unfold D; rw [hg, centralizer_comap]
  have hdu : D = Subgroup.centralizer {e u} := by unfold D; rw [hu, centralizer_comap]
  have hw' (y : N) (hy : y ∈ D) : χ y = 1 := by
    simpa only [hχ, e.apply_symm_apply] using hw (e.symm y) hy
  have hr' (y : N) : MeasurePreserving (rightTranslate D y) (ν.map E) (ν.map E) := by
    refine ⟨(rightTranslate D y).continuous.measurable, ?_⟩
    have heq : rightTranslate D y ∘ E = E ∘ rightTranslate C (e.symm y) := by
      funext q
      induction q using Quotient.inductionOn with
      | h x => simp only [Function.comp_apply, he, rightTranslate_mk, map_mul, e.apply_symm_apply]
    rw [Measure.map_map (rightTranslate D y).continuous.measurable E.continuous.measurable,
      heq, ← Measure.map_map E.continuous.measurable (rightTranslate C (e.symm y)).continuous.measurable,
      (hr _).map_eq]
  have hi (v : M) (θ : N →* ℂˣ) (ψ : M →* ℂˣ) (hθ : ∀ x, ψ x = θ (e x))
      (hv : D = Subgroup.centralizer {e v}) (ht : ∀ y ∈ D, θ y = 1) :
      (∫ q, relativeUnitOrbitValue K (e v) θ q.out ∂ν.map E) =
        ∫ q, relativeUnitOrbitValue J v ψ q.out ∂ν := by
    rw [E.measurableEmbedding.integral_map]
    apply integral_congr_ae
    filter_upwards with q
    have heq : E q = leftQuotientMap D (e q.out) := congrArg E (Quotient.out_eq q).symm
    rw [heq, orbitValue_out K D _ _ hv ht]
    simp only [relativeUnitOrbitValue, hθ, hJ, map_inv, map_mul]
  have hm := h D hdg hdu hw' (ν.map E) (Measure.Regular.map E) hr'
  rw [hi u χ ω hχ hdu hw', hi g 1 1 (fun _ => rfl) hdg (fun _ _ => rfl)] at hm
  exact hm

end Transport

section Product

open TraceFormula _root_.Topology

variable {ι : Type*} {M : ι → Type*} [∀ i, Group (M i)]

private theorem mem_product_centralizer (g x : ∀ i, M i) :
    x ∈ Subgroup.centralizer {g} ↔ ∀ i, x i ∈ Subgroup.centralizer {g i} := by
  simp only [Subgroup.mem_centralizer_singleton_iff, funext_iff, Pi.mul_apply]

private theorem mem_single_centralizer (g : ∀ i, M i) (i : ι) (x : M i) :
    Pi.mulSingle i x ∈ Subgroup.centralizer {g} ↔ x ∈ Subgroup.centralizer {g i} := by
  rw [mem_product_centralizer]
  constructor
  · intro h
    simpa only [Pi.mulSingle_eq_same] using h i
  · intro hx j
    by_cases hj : j = i
    · subst j
      rwa [Pi.mulSingle_eq_same]
    rw [Pi.mulSingle_eq_of_ne hj]
    exact Subgroup.one_mem _

variable [Fintype ι]

private theorem orbitValue_pi (J : ∀ i, Subgroup (M i)) (u : ∀ i, M i)
    (ω : (∀ i, M i) →* ℂˣ) (χ : ∀ i, M i →* ℂˣ) (hχ : ∀ x, ω x = ∏ i, χ i (x i))
    (x : ∀ i, M i) :
    relativeUnitOrbitValue (Subgroup.pi Set.univ J) u ω x =
      ∏ i, relativeUnitOrbitValue (J i) (u i) (χ i) (x i) := by
  simp only [relativeUnitOrbitValue, hχ, Units.coe_prod, Finset.prod_mul_distrib,
    Subgroup.mem_pi, Set.mem_univ, true_implies, Pi.mul_apply, Pi.inv_apply]
  congr 1
  split_ifs with h
  · exact (Finset.prod_eq_one (fun i _ => ite_eq_left (h i))).symm
  · obtain ⟨i, hi⟩ := not_forall.mp h
    exact (Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)).symm

variable [∀ i, TopologicalSpace (M i)] [∀ i, IsTopologicalGroup (M i)]
  [∀ i, SecondCountableTopology (M i)]

private theorem integral_orbitValue_pi (J D : ∀ i, Subgroup (M i)) (u : ∀ i, M i)
    (ω : (∀ i, M i) →* ℂˣ) (χ : ∀ i, M i →* ℂˣ) (hχ : ∀ x, ω x = ∏ i, χ i (x i))
    (hu : ∀ i, D i = Subgroup.centralizer {u i}) (hw : ∀ i, ∀ x ∈ D i, χ i x = 1)
    (C : Subgroup (∀ i, M i)) (hC : ∀ x, x ∈ C ↔ ∀ i, x i ∈ D i)
    (ν : Measure (LeftQuotient C)) (ρ : ∀ i, Measure (LeftQuotient (D i)))
    [∀ i, SigmaFinite (ρ i)]
    (he : MeasurePreserving (piLeftQuotientHomeomorph D C hC) ν (Measure.pi ρ)) :
    (∫ q, relativeUnitOrbitValue (Subgroup.pi Set.univ J) u ω q.out ∂ν) =
      ∏ i, ∫ q, relativeUnitOrbitValue (J i) (u i) (χ i) q.out ∂ρ i := by
  let E := piLeftQuotientHomeomorph D C hC
  let Φ (i : ι) (q : LeftQuotient (D i)) := relativeUnitOrbitValue (J i) (u i) (χ i) q.out
  let : ∀ i, SecondCountableTopology (LeftQuotient (D i)) := fun i =>
    IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap (D i))
  have hf (q : LeftQuotient C) : relativeUnitOrbitValue (Subgroup.pi Set.univ J) u ω q.out =
      ∏ i, Φ i (E q i) := by
    rw [orbitValue_pi J u ω χ hχ]
    refine Finset.prod_congr rfl fun i _ => ?_
    have heq : E q i = leftQuotientMap (D i) (q.out i) :=
      congrArg (fun p => E p i) (Quotient.out_eq q).symm
    rw [heq]
    exact (orbitValue_out (J i) (D i) _ _ (hu i) (hw i) _).symm
  simp_rw [hf]
  rw [he.integral_comp E.measurableEmbedding (fun p => ∏ i, Φ i (p i))]
  exact integral_fintype_prod_eq_prod Φ

variable [∀ i, T2Space (M i)] [∀ i, LocallyCompactSpace (M i)]
    [∀ i, MeasurableSpace (M i)] [∀ i, BorelSpace (M i)]

set_option maxHeartbeats 800000 in
/-- Factor comparisons imply the comparison on the product for every regular
right invariant quotient measure. Both groups and stabilizers carry two-sided Haar measures. -/
theorem RelativeUnitComparison.pi (J : ∀ i, Subgroup (M i)) (g u : ∀ i, M i)
    (ω : (∀ i, M i) →* ℂˣ) (χ : ∀ i, M i →* ℂˣ) (hχ : ∀ x, ω x = ∏ i, χ i (x i))
    (a b : ι → ℂ) (h : ∀ i, RelativeUnitComparison (J i) (g i) (u i) (χ i) (a i) (b i))
    (μ : ∀ i, Measure (M i)) [∀ i, (μ i).IsHaarMeasure] [∀ i, (μ i).IsMulRightInvariant]
    (τ : ∀ i, Measure (Subgroup.centralizer {g i} : Subgroup (M i)))
    [∀ i, (τ i).IsHaarMeasure] [∀ i, (τ i).IsMulRightInvariant] :
    RelativeUnitComparison (Subgroup.pi Set.univ J) g u ω (∏ i, a i) (∏ i, b i) := by
  rw [comparison_iff]
  intro C hg hu hw ν hν hr
  by_cases hzero : ν = 0
  · simp [hzero]
  let D (i : ι) : Subgroup (M i) := Subgroup.centralizer {g i}
  have hC (x : ∀ i, M i) : x ∈ C ↔ ∀ i, x i ∈ D i := by
    rw [hg]; exact mem_product_centralizer g x
  have hD (i : ι) : D i = Subgroup.centralizer {u i} := by
    ext x
    change x ∈ Subgroup.centralizer {g i} ↔ _
    rw [← mem_single_centralizer g, ← mem_single_centralizer u, ← hg, ← hu]
  have hw' (i : ι) (x : M i) (hx : x ∈ D i) : χ i x = 1 := by
    have hx' : Pi.mulSingle i x ∈ C := by
      rw [hg, mem_single_centralizer]; exact hx
    have he := hw _ hx'
    rw [hχ, Finset.prod_eq_single i, Pi.mulSingle_eq_same] at he
    · exact he
    · intro j _ hj
      rw [Pi.mulSingle_eq_of_ne hj, map_one]
    · simp
  have hc (i : ι) : IsClosed (D i : Set (M i)) := Set.isClosed_centralizer {g i}
  let : ∀ i, LocallyCompactSpace (D i) := fun i => (hc i).locallyCompactSpace
  let : ∀ i, SecondCountableTopology (D i) := fun _ => IsEmbedding.subtypeVal.secondCountableTopology
  let : ∀ i, (μ i).Regular := fun _ => Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : ∀ i, (τ i).Regular := fun _ => Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  choose ρ hρ using fun i => compatibleMeasureExists (D i) (hc i) (μ i) (τ i)
  let : ∀ i, T2Space (LeftQuotient (D i)) := fun i => leftQuotient_t2Space _ (hc i)
  let : ∀ i, LocallyCompactSpace (LeftQuotient (D i)) := fun i => leftQuotient_locallyCompactSpace _
  let : ∀ i, SecondCountableTopology (LeftQuotient (D i)) := fun i =>
    IsOpenQuotientMap.secondCountableTopology (leftQuotient_isOpenQuotientMap (D i))
  let : ∀ i, (ρ i).Regular := fun i => (hρ i).regular
  let : ∀ i, SigmaFinite (ρ i) := fun i => inferInstance
  obtain ⟨μC, h₁, h₂, _, ν₀, h₀, he⟩ := exists_compatible_piLeftQuotient D C hC hc μ τ
    (fun i => inferInstance) (fun i => inferInstance) ρ hρ
  have h0 : (∏ i, a i) * (∫ q, relativeUnitOrbitValue (Subgroup.pi Set.univ J) u ω q.out ∂ν₀) =
      (∏ i, b i) * (∫ q, relativeUnitOrbitValue (Subgroup.pi Set.univ J) g 1 q.out ∂ν₀) := by
    rw [integral_orbitValue_pi J D u ω χ hχ hD hw' C hC ν₀ ρ he,
      integral_orbitValue_pi J D g 1 (fun _ => 1) (by simp) (fun _ => rfl)
        (fun _ _ _ => rfl) C hC ν₀ ρ he, ← Finset.prod_mul_distrib, ← Finset.prod_mul_distrib]
    exact Finset.prod_congr rfl fun i _ => (comparison_iff _ _ _ _ _ _).mp (h i)
      (D i) rfl (hD i) (hw' i) (ρ i) (hρ i).regular (hρ i).right_invariant
  have hc' := isClosed_of_forall_mem_iff D C hC hc
  let : LocallyCompactSpace C := hc'.locallyCompactSpace
  let : SecondCountableTopology C := IsEmbedding.subtypeVal.secondCountableTopology
  let : μC.Regular := Measure.Regular.of_sigmaCompactSpace_of_isLocallyFiniteMeasure _
  let : ν₀.Regular := h₀.regular
  obtain ⟨t, ht, rfl⟩ := exists_pos_smul_eq_of_rightInvariant_quotient C hc' μC ν ν₀
    hzero h₀.nonzero hr h₀.right_invariant
  simp only [integral_smul_measure, ENNReal.toReal_ofReal ht.le, Complex.real_smul]
  simpa only [mul_left_comm _ (t : ℂ)] using congrArg ((t : ℂ) * ·) h0

end Product

end Langlands.KazhdanPatterson

import Langlands.Representation.RealReductive.CartanSemisimpleSelector
import Langlands.Geometry.Manifold.LinearLieGroup.SemisimpleConjugationCoordinates

/-! # Compact lifting of conjugates of semisimple elements -/

noncomputable section

set_option autoImplicit false

open Filter Topology Set Module Polynomial Langlands.LinearLieGroup
open Langlands.HarmonicAnalysis.UnitConjugation
open scoped Pointwise

namespace Langlands.RealReductive.RealReductiveGroup

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] {H : Subgroup Aˣ} {V : Submodule ℝ A}
    (h : IsExpLieAlgebra H V)

local notation "ι" => fun g : H => ((g : Aˣ) : A)

omit [CompleteSpace A] [FiniteDimensional ℝ A] in
private theorem root_conj (a s : H) (p : ℝ[X]) :
    aeval ((ι) (a * s * a⁻¹)) p = 0 ↔ aeval ((ι) s) p = 0 := by
  let e := MulSemiringAction.toAlgEquiv ℝ A (ConjAct.toConjAct a.val)
  change aeval (e ((ι) s)) p = 0 ↔ _
  rw [aeval_algHom_apply, map_eq_zero_iff e e.injective]

private theorem isCompl_of_root (s : H) {p : ℝ[X]} (hp : p.Separable)
    (hs : aeval ((ι) s) p = 0) :
    IsCompl (LinearMap.range (h.adjointDifference s)) (LinearMap.ker (h.adjointDifference s)) := by
  let D := h.adjointDifference s
  apply (Submodule.isCompl_iff_disjoint _ _ D.finrank_range_add_finrank_ker.ge).mpr
  have hss : (Algebra.lmul ℝ A ((ι) s)).IsSemisimple := by
    apply Module.End.isSemisimple_of_squarefree_aeval_eq_zero hp.squarefree
    rw [aeval_algHom_apply, hs, map_zero]
  have hc := isCompl_centralizer_range_adjoint hss
  let u := s.val
  have he (X : V) : (D X : A) = (↑u⁻¹ : A) * (X : A) * (u : A) - X := by
    change (h.adjoint s⁻¹ X : A) - X = _
    rw [h.adjoint_val, Subgroup.coe_inv, inv_inv]
  rw [Submodule.disjoint_def]
  rintro Y ⟨X,rfl⟩ hY
  apply Subtype.ext
  apply Submodule.disjoint_def.mp hc.disjoint
  · apply (Subalgebra.mem_centralizer_iff ℝ).mpr
    intro a ha
    rw [mem_singleton_iff.mp ha]
    have hz : (D (D X) : A) = 0 := congrArg Subtype.val (LinearMap.mem_ker.mp hY)
    rw [he, sub_eq_zero] at hz
    have hz' := congrArg (fun w : A => (u : A) * w) hz
    simp only [← mul_assoc, Units.mul_inv, one_mul] at hz'
    exact hz'.symm
  · refine ⟨-((↑u⁻¹ : A) * (X : A)), ?_⟩
    change (u : A) * _ - _ * (u : A) = (D X : A)
    rw [he, mul_neg, neg_mul, ← mul_assoc, Units.mul_inv, one_mul, neg_sub_neg]

include h in
private theorem nearby_root_conjugator (s : H) {p : ℝ[X]} (hp : p.Separable)
    (hs : aeval ((ι) s) p = 0) (B : Set H) (hB : B ∈ 𝓝 1) :
    ∀ᶠ y in 𝓝 s, aeval ((ι) y) p = 0 → ∃ b ∈ B, y = b * s * b⁻¹ := by
  obtain ⟨e, he0, he⟩ := h.semisimpleConjugationCoordinates s (isCompl_of_root h s hp hs)
  have h0 : e 0 = s := (he he0).trans (h.conjugationSlice_zero s)
  have ht : s ∈ e.target := by simpa only [h0] using e.map_source he0
  have hinv : e.symm s = 0 := by simpa only [h0] using e.left_inv he0
  have hlim : Tendsto e.symm (𝓝 s) (𝓝 0) := by simpa only [hinv] using (e.continuousAt_symm ht).tendsto
  let b := fun y => h.expG ((e.symm y).1 : V)
  let z := fun y => s * h.expG ((e.symm y).2 : V)
  have hb : Tendsto b (𝓝 s) (𝓝 1) := by
    simpa [b, Function.comp_def] using h.continuous_expG.continuousAt.tendsto.comp
      (continuous_subtype_val.continuousAt.tendsto.comp hlim.fst_nhds)
  have hz : Tendsto z (𝓝 s) (𝓝 s) := by
    simpa [z, Function.comp_def] using (tendsto_const_nhds (x := s)).mul
      (h.continuous_expG.continuousAt.tendsto.comp
        (continuous_subtype_val.continuousAt.tendsto.comp hlim.snd_nhds))
  have hz' := (Units.continuous_val.comp continuous_subtype_val).continuousAt.tendsto.comp hz
  filter_upwards [hb.eventually_mem hB, e.open_target.mem_nhds ht,
    hz'.eventually (eventually_eq_of_commute_aeval_eq_zero _ hp hs)] with y hy hyt hr hyroot
  have hy' : y = b y * z y * (b y)⁻¹ := by
    have hy' := (e.right_inv hyt).symm.trans (he (e.map_target hyt))
    rw [IsExpLieAlgebra.conjugationSlice, h.expG_neg] at hy'
    exact hy'
  have hzy : aeval ((ι) (z y)) p = 0 := (root_conj (b y) (z y) p).mp (by rwa [← hy'])
  have hc : Commute s (z y) := (Commute.refl s).mul_right
    (h.commute_expG_of_mem_ker_adjointDifference s (e.symm y).2).symm
  have heq : z y = s := Subtype.ext (Units.ext (hr (congrArg (ι) hc.eq) hzy))
  exact ⟨b y, hy, by rwa [← heq]⟩

include h in
/-- Conjugates in a compact set of a root of a separable polynomial can all be
realized by conjugators in one compact set. -/
theorem compact_semisimple_conjugators (s : H) {p : ℝ[X]} (hp : p.Separable)
    (hs : aeval ((ι) s) p = 0) {K : Set H} (hK : IsCompact K) :
    ∃ B : Set H, IsCompact B ∧ ∀ x : H, x⁻¹ * s * x ∈ K →
      ∃ b ∈ B, x⁻¹ * s * x = b⁻¹ * s * b := by
  classical
  let : LocallyCompactSpace H := h.locallyCompactSpace
  obtain ⟨T, hT, ht⟩ := exists_compact_mem_nhds (1 : H)
  let C := K ∩ {y : H | aeval ((ι) y) p = 0}
  have hC : IsCompact C := hK.inter_right (isClosed_eq (p.continuous_aeval.comp
    (Units.continuous_val.comp continuous_subtype_val)) continuous_const)
  have loc (y : C) : ∃ U : Set H, IsOpen U ∧ y.val ∈ U ∧
      ∃ B : Set H, IsCompact B ∧ ∀ x : H, x⁻¹ * s * x ∈ U →
        ∃ b ∈ B, x⁻¹ * s * x = b⁻¹ * s * b := by
    obtain ⟨U,hU,hUo,hy⟩ := mem_nhds_iff.mp (nearby_root_conjugator h y.val hp y.2.2 T ht)
    refine ⟨U,hUo,hy,?_⟩
    by_cases hconj : ∃ a : H, y.val = a⁻¹ * s * a
    · obtain ⟨a,ha⟩ := hconj
      refine ⟨(fun t => a * t⁻¹) '' T, hT.image (by fun_prop), fun x hx => ?_⟩
      obtain ⟨t,ht,he⟩ := hU hx (by simpa using (root_conj x⁻¹ s p).mpr hs)
      exact ⟨a * t⁻¹, ⟨t,ht,rfl⟩, by rw [he, ha]; group⟩
    · refine ⟨∅, isCompact_empty, fun x hx => ?_⟩
      obtain ⟨t,ht,he⟩ := hU hx (by simpa using (root_conj x⁻¹ s p).mpr hs)
      exact (hconj ⟨x * t, by rw [mul_inv_rev, mul_assoc, mul_assoc, ← mul_assoc x⁻¹, ← mul_assoc (x⁻¹ * s), he]; group⟩).elim
  choose U hU hmem B hB hb using loc
  obtain ⟨F,hF⟩ := hC.elim_finite_subcover U hU fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hmem _⟩
  refine ⟨⋃ y ∈ F, B y, F.finite_toSet.isCompact_biUnion (fun y _ => hB y), fun x hx => ?_⟩
  have hx' : x⁻¹ * s * x ∈ C := ⟨hx, by simpa using (root_conj x⁻¹ s p).mpr hs⟩
  obtain ⟨y,hy,hu⟩ := mem_iUnion₂.mp (hF hx')
  obtain ⟨b,hb',he⟩ := hb y x hu
  exact ⟨b,mem_iUnion₂.mpr ⟨y,hy,hb'⟩,he⟩

end Langlands.RealReductive.RealReductiveGroup

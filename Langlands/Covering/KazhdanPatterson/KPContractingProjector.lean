import Langlands.Covering.KazhdanPatterson.KPSmallPolynomialRoots
import Langlands.HarmonicAnalysis.UnitConjugation.SemisimpleOrbitalConvergence
import Mathlib.Topology.Algebra.Group.SubmonoidClosure

/-! # Recovering a contracting projector on an orbit closure -/

noncomputable section
namespace Langlands.KazhdanPatterson

open Set Filter _root_.Topology HarmonicAnalysis UnitConjugation
open _root_.Algebra _root_.Polynomial

section
variable (F : Type) [NontriviallyNormedField F] [CompleteSpace F]
  {R : Type} [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]

private theorem limit_mem_adjoin {x : Rˣ} {z e : R} (hc : Commute x.val z)
    {K : Subgroup Rˣ} (hK : IsCompact (K : Set Rˣ)) (hx : x ∈ K)
    (hz : Tendsto (fun j : ℕ => z ^ j) atTop (𝓝 e)) : e ∈ F[x.val * z] := by
  let B := adjoin F ({x.val * z} : Set R)
  have hB : IsClosed (B : Set R) := B.toSubmodule.closed_of_finiteDimensional
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hx' : MapClusterPt (1 : R) atTop (fun j : ℕ => x.val ^ j) := by
    have h : Continuous (fun u : K => u.val.val) := Units.continuous_val.comp continuous_subtype_val
    simpa only [Function.comp_def, Subgroup.coe_pow, Units.val_pow_eq_pow_val, Subgroup.coe_one, Units.val_one]
      using (mapClusterPt_one_atTop_pow (⟨x,hx⟩ : K)).continuousAt_comp h.continuousAt
  change e ∈ (B : Set R)
  rw [← hB.closure_eq]
  apply mem_closure_iff.mpr
  intro U hU he
  have h : (fun p : R × R => p.1 * p.2) ⁻¹' U ∈ 𝓝 ((1 : R),e) :=
    (hU.preimage (continuous_fst.mul continuous_snd)).mem_nhds (by simpa)
  obtain ⟨V,hV,W,hW,hsub⟩ := mem_nhds_prod_iff.mp h
  obtain ⟨j,hj,hj'⟩ := ((mapClusterPt_iff_frequently.mp hx' V hV).and_eventually (hz hW)).exists
  refine ⟨x.val ^ j * z ^ j,hsub (show (x.val ^ j,z ^ j) ∈ V ×ˢ W from ⟨hj,hj'⟩),?_⟩
  rw [← hc.mul_pow]
  exact B.pow_mem (subset_adjoin (mem_singleton _)) j

omit [CompleteSpace F] [FiniteDimensional F R] in
private theorem eval_conj (p : F[X]) (u : Rˣ) (y : R) :
    aeval (conjugationHomeomorph u y) p = conjugationHomeomorph u (aeval y p) :=
  aeval_algHom_apply (BaseChange.unitConjugationAlgEquiv (F := F) u).toAlgHom y p

omit [CompleteSpace F] [FiniteDimensional F R] in
private theorem eval_closure {a b : R}
    (hb : b ∈ closure (range fun u : Rˣ => conjugationHomeomorph u a)) (p : F[X]) :
    aeval b p ∈ closure (range fun u : Rˣ => conjugationHomeomorph u (aeval a p)) := by
  refine closure_minimal ?_ (isClosed_closure.preimage p.continuous_aeval) hb
  rintro _ ⟨u,rfl⟩
  exact subset_closure ⟨u,(eval_conj F p u a).symm⟩

private theorem straighten {a b e : R} (he : IsIdempotentElem e) (ha : e ∈ F[a])
    (hb : b ∈ closure (range fun u : Rˣ => conjugationHomeomorph u a)) :
    ∃ (u : Rˣ) (p : F[X]), aeval a p = e ∧ aeval (conjugationHomeomorph u b) p = e := by
  rw [adjoin_singleton_eq_range_aeval] at ha
  obtain ⟨p,hp⟩ := ha
  change aeval a p = e at hp
  have hc := eval_closure F hb p
  rw [hp] at hc
  have hsep : (X * (X - C 1) : F[X]).Separable :=
    separable_X.mul separable_X_sub_C ⟨1,-1,by rw [map_one]; ring⟩
  let : IsModuleTopology F R := isModuleTopologyOfFiniteDimensional
  have hcl := isClosed_conjugationSaturation_of_separable F (x := e) hsep
    (by simp [mul_sub, he.eq])
  have hmem : aeval b p ∈ conjugationSaturation {e} := by
    refine closure_minimal ?_ hcl hc
    rintro _ ⟨u,rfl⟩
    exact mem_conjugationSaturation_iff.mpr ⟨u,e,rfl,rfl⟩
  obtain ⟨u,v,hv, hu⟩ := mem_conjugationSaturation_iff.mp hmem
  rw [mem_singleton_iff] at hv
  subst v
  change conjugationHomeomorph u e = aeval b p at hu
  refine ⟨u⁻¹,p,hp,?_⟩
  rw [eval_conj,← hu,← conjugationHomeomorph_mul,inv_mul_cancel,conjugationHomeomorph_one]

end

/-- The projector can be recovered by a polynomial throughout the orbit closure,
up to conjugacy, and removing the translation preserves the orbit closure condition. -/
def KPContractingProjectorStatement : Prop :=
  ∀ (F R : Type) [NontriviallyNormedField F] [CompleteSpace F]
    [NormedRing R] [NormedAlgebra F R] [FiniteDimensional F R]
    (K : Subgroup Rˣ), IsCompact (K : Set Rˣ) → ∀ (x z : Rˣ) (e b : R) (n : ℕ),
    x ∈ K → Commute x.val z.val → IsIdempotentElem e → (z⁻¹ : Rˣ).val ∈ F[e] →
    Tendsto (fun j : ℕ => (z.val ^ n) ^ j) atTop (𝓝 e) →
    b ∈ closure (range fun u : Rˣ => conjugationHomeomorph u (x.val * z.val ^ n)) →
    ∃ u : Rˣ, e ∈ F[conjugationHomeomorph u b] ∧
      conjugationHomeomorph u b * ((z⁻¹ : Rˣ).val ^ n) ∈
        closure (range fun v : Rˣ => conjugationHomeomorph v x.val)

theorem kpContractingProjector : KPContractingProjectorStatement := by
  intro F R _ _ _ _ _ K hK x z e b n hx hc he hi hz hb
  have ha := limit_mem_adjoin F (hc.pow_right n) hK hx hz
  obtain ⟨u,p,hp,hp'⟩ := straighten F he ha hb
  refine ⟨u,?_,?_⟩
  · rw [adjoin_singleton_eq_range_aeval]
    exact ⟨p,hp'⟩
  have hub : conjugationHomeomorph u b ∈ closure
      (range fun v : Rˣ => conjugationHomeomorph v (x.val * z.val ^ n)) := by
    refine closure_minimal ?_ (isClosed_closure.preimage (conjugationHomeomorph u).continuous) hb
    rintro _ ⟨v,rfl⟩
    exact subset_closure ⟨u*v,conjugationHomeomorph_mul _ _ _⟩
  rw [adjoin_singleton_eq_range_aeval] at hi
  obtain ⟨q,hq⟩ := hi
  change aeval e q = (z⁻¹ : Rˣ).val at hq
  have h := eval_closure F hub (X * (q.comp p) ^ n)
  simp only [map_mul,aeval_X,map_pow,aeval_comp,hp,hp',hq] at h
  simp only [mul_assoc,
    ← Units.val_pow_eq_pow_val,inv_pow,Units.mul_inv,mul_one] at h
  exact h

/-- Removing a translation in the generated algebra reduces polynomial root
existence to polynomial root existence for the untranslated element. -/
theorem kpPolynomialRoots_translate {F R : Type} [Field F] [Ring R] [Algebra F R]
    {b : R} {z : Rˣ} {n : ℕ} (hz : z.val ∈ F[b]) (hi : (z⁻¹ : Rˣ).val ∈ F[b])
    (h : (kpPolynomialRoots F n (b * (z⁻¹ : Rˣ).val ^ n)).Nonempty) :
    (kpPolynomialRoots F n b).Nonempty := by
  obtain ⟨w,hw,he⟩ := h
  have hw' : w ∈ F[b] := adjoin_singleton_le
    ((adjoin F {b}).mul_mem (subset_adjoin (mem_singleton b)) ((adjoin F {b}).pow_mem hi n)) hw
  have hc : Commute w z.val := commute_of_mem_adjoin_singleton_of_commute hz
    (commute_of_mem_adjoin_self hw').symm
  refine ⟨w * z.val,(adjoin F {b}).mul_mem hw' hz,?_⟩
  rw [hc.mul_pow, he, mul_assoc, ← Units.val_pow_eq_pow_val, ← Units.val_pow_eq_pow_val,
    inv_pow,Units.inv_mul,mul_one]

end Langlands.KazhdanPatterson

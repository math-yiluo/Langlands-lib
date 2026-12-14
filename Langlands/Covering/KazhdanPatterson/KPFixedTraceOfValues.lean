import Langlands.Covering.KazhdanPatterson.KPCentralTraceDecay
import Langlands.Covering.KazhdanPatterson.KPJacquetTraceDecay
import Langlands.Representation.Hecke.ActionProjection

/-! # From central character values to power traces on fixed vectors -/

namespace Langlands.KazhdanPatterson

open MeasureTheory HarmonicAnalysis Hecke Filter
open scoped _root_.Topology Classical

variable {G : Type} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  [MeasurableSpace G] [BorelSpace G] {ι : Type} [Fintype ι]

/-- A translated normalized indicator measures a power trace on fixed vectors. -/
theorem kpFixedCentralEnd_trace (μ : Measure G) [μ.IsHaarMeasure]
    (A : SmoothRep.{0, 0, 0} ℂ G) (ha : IsAdmissible A.representation) (w : Subgroup.center G)
    (K : OpenSubgroup G) (hK : IsCompact (K : Set G)) (k : ℕ) :
    Character.distribution μ A.representation ha (TestFunction.leftTranslate (w.val ^ k)
      (HeckeAlgebra.normalizedIndicator μ K hK)) =
      LinearMap.trace ℂ _ (kpFixedCentralEnd A w K ^ k) := by
  let E := fixedVectors A.representation K.toSubgroup
  have : FiniteDimensional ℂ E := ha.2 K
  let p := fixedProjection μ A.representation ha.1 K hK
  let T := kpFixedCentralEnd A w K
  let j := E.subtype.comp (T ^ k)
  let e : SchwartzBruhat G := HeckeAlgebra.normalizedIndicator μ K hK
  let f := TestFunction.leftTranslate (w.val ^ k) e
  have hp (l : ℕ) (v : E) : ((T ^ l) v : A) = A.representation (w.val ^ l) v := by
    induction l with
    | zero => simp
    | succ l ih =>
      rw [pow_succ', Module.End.mul_apply, pow_succ', map_mul, Module.End.mul_apply, ← ih]
      rfl
  have hfactor : (Character.finiteRankIntegratedAction μ A.representation ha f).val = j.comp p := by
    rw [Character.finiteRankIntegratedAction_coe]
    refine LinearMap.ext fun v => ?_
    exact (integratedAction_leftTranslate μ A.representation ha.1 (w.val ^ k) e v).trans
      (hp k (p v)).symm
  have hc : p.comp j = T ^ k := LinearMap.ext fun v =>
    fixedProjection_fixed μ A.representation ha.1 K hK ((T ^ k) v)
  exact (FiniteRankEnd.trace_eq_of_factorization _ p j hfactor).trans
    (congrArg (LinearMap.trace ℂ _) hc)

omit [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G] [MeasurableSpace G]
  [BorelSpace G] in
/-- A finite-order difference between central lifts preserves decay on all tests. -/
theorem kpTraceDecayChangeLift (T : Distribution G) (z w : Subgroup.center G)
    (hzw : IsOfFinOrder (z.val⁻¹ * w.val))
    (h : ∀ f : SchwartzBruhat G, Tendsto (fun k : ℕ => T (TestFunction.leftTranslate (z.val ^ k) f))
      atTop (𝓝 0)) (f : SchwartzBruhat G) :
    Tendsto (fun k : ℕ => T (TestFunction.leftTranslate (w.val ^ k) f)) atTop (𝓝 0) := by
  let d := z.val⁻¹ * w.val
  have hc : Commute z.val d := (Subgroup.mem_center_iff.mp z.property d).symm
  intro U hU
  have hu : ∀ᶠ k : ℕ in atTop, ∀ j : Fin (orderOf d),
      T (TestFunction.leftTranslate (z.val ^ k) (TestFunction.leftTranslate (d ^ j.val) f)) ∈ U :=
    eventually_all.mpr fun j => (h _).eventually hU
  change ∀ᶠ k : ℕ in atTop, T (TestFunction.leftTranslate (w.val ^ k) f) ∈ U
  filter_upwards [hu] with k hk
  have H := hk ⟨k % orderOf d, Nat.mod_lt _ hzw.orderOf_pos⟩
  have he : z.val * d = w.val := mul_inv_cancel_left _ _
  rw [pow_mod_orderOf, ← TestFunction.leftTranslate_mul, ← hc.mul_pow, he] at H
  exact H

/-- Decay on a detecting set implies the fixed-vector condition, also for
another central lift differing by an element of finite order. -/
theorem kpFixedTraceOfValues (μ : Measure G) [μ.IsHaarMeasure] (S : Set G)
    (z w : Subgroup.center G) (hzw : IsOfFinOrder (z.val⁻¹ * w.val))
    (J : ι → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (J i).IsAdmissible)
    (hl : ∀ i, (J i).HasFiniteLength) (hd : DetectsSubquotientSums μ S J)
    (hv : HasCentralValueDecay μ S z.val J ha) (i : ι) : HasPositiveFixedTraceDecay J w i := by
  intro U
  obtain ⟨K, hK, hKU⟩ := Renard.CompactRepresentation.ProjectionDistribution.compactOpenCofinal U
  refine ⟨K, hKU, {i}, by simp, fun _ => 1, fun _ => one_pos, ?_⟩
  have h := kpTraceDecayChangeLift _ z w hzw (kpCentralTraceDecay μ S z J ha hl hd hv i)
    (HeckeAlgebra.normalizedIndicator μ K hK)
  have ht := fun k => kpFixedCentralEnd_trace μ (J i) (ha i) w K hK k
  simp only [Complex.ofReal_one, one_mul]
  have he (k : ℕ) : (∑ j : ↥({i} : Finset ι), LinearMap.trace ℂ _
      (kpFixedCentralEnd (J j.val) w K ^ k)) = LinearMap.trace ℂ _ (kpFixedCentralEnd (J i) w K ^ k) := by
    simp
  simp only [he]
  exact h.congr' (Eventually.of_forall ht)

def KPFixedTraceOfValuesStatement : Prop :=
  ∀ (G : Type) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (S : Set G) (z w : Subgroup.center G), IsOfFinOrder (z.val⁻¹ * w.val) →
    ∀ (ι : Type) [Fintype ι] (J : ι → SmoothRep.{0, 0, 0} ℂ G) (ha : ∀ i, (J i).IsAdmissible),
    (∀ i, (J i).HasFiniteLength) → DetectsSubquotientSums μ S J →
    HasCentralValueDecay μ S z.val J ha → ∀ i, HasPositiveFixedTraceDecay J w i

theorem kpFixedTraceOfValues_proof : KPFixedTraceOfValuesStatement := by
  intro G _ _ _ _ _ _ _ _ μ _ S z w hzw ι _
  exact kpFixedTraceOfValues μ S z w hzw

end Langlands.KazhdanPatterson

import Langlands.BaseChange.CompactCharacterBound.PointwiseDescent
import Langlands.BaseChange.TwistedCharacter.TranslatedCosetCharacter
import Langlands.LinearAlgebra.FiniteRankTraceExact
import Langlands.Representation.Clifford.CoinductionIsotypic

/-! # Character comparison on two open cosets -/

noncomputable section

namespace Langlands.KazhdanPatterson.TensorCharacter

open MeasureTheory HarmonicAnalysis JacquetLanglands BaseChange BaseChange.CompactCharacterBound
open _root_.Topology
open scoped ENNReal

variable {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]

private theorem copies (k : ℕ) (T : finiteRankEnd V) :
    ∃ S : finiteRankEnd (Fin k → V), (∀ v i, S.val v i = T.val (v i)) ∧
      FiniteRankEnd.trace S = k * FiniteRankEnd.trace T := by
  let p : Fin k → (Fin k → V) →ₗ[ℂ] V := fun i => LinearMap.proj i
  let s := LinearMap.single ℂ (fun _ : Fin k => V)
  let U : Fin k → finiteRankEnd (Fin k → V) := fun i =>
    ⟨(s i).comp (T.val.comp (p i)), (T.property.comp_right (p i)).comp_left (s i)⟩
  refine ⟨∑ i, U i, ?_, ?_⟩
  · intro v i
    rw [Submodule.coe_sum, LinearMap.sum_apply, Finset.sum_apply]
    change ∑ j : Fin k, (Pi.single j (T.val (v j)) : Fin k → V) i = _
    simp
  · have hu (i : Fin k) : FiniteRankEnd.trace (U i) = FiniteRankEnd.trace T := by
      dsimp only [U]
      rw [FiniteRankEnd.trace_comp_of_hasNoetherianRange (T.val.comp (p i))
        (T.property.comp_right (p i)) (s i)]
      apply congrArg FiniteRankEnd.trace
      apply Subtype.ext
      ext v
      change T.val ((Pi.single i v : Fin k → V) i) = T.val v
      rw [Pi.single_eq_same]
    simp only [map_sum, hu, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

variable {G H : Type} [Group G] [Group H] [TopologicalSpace G] [TopologicalSpace H]
  [IsTopologicalGroup G] [IsTopologicalGroup H] [T2Space G] [T2Space H]
  [LocallyCompactSpace G] [LocallyCompactSpace H]
  [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H]
  (π : Representation ℂ G V) (hπ : IsAdmissible π)
  (ρ : Representation ℂ H W) (hρ : IsAdmissible ρ)

section Tests

variable [MeasurableSpace G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  {S : Type} [TopologicalSpace S] [MeasurableSpace S] [BorelSpace S]
  {j : S → G} {l : S → H} (hj : IsOpenEmbedding j) (hl : IsOpenEmbedding l)
  (μ : Measure G) [μ.IsHaarMeasure] (ν : Measure H) [ν.IsHaarMeasure]
  (hm : μ.comap j = ν.comap l)

include hm in
omit [LocallyCompactSpace G] [LocallyCompactSpace H] [TotallyDisconnectedSpace G] [TotallyDisconnectedSpace H] in
private theorem entry (A : V →ₗ[ℂ] W) (hA : ∀ s v, A (π (j s) v) = ρ (l s) (A v))
    (f : SchwartzBruhat S) (v : V) :
    A (Hecke.integratedAction μ π hπ.1 (openEmbeddingTestExtension hj f) v) =
      Hecke.integratedAction ν ρ hρ.1 (openEmbeddingTestExtension hl f) (A v) := by
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro a
  rw [map_sub, sub_eq_zero, ← LinearMap.comp_apply, Hecke.integratedAction_dual,
    Hecke.integratedAction_dual, integral_openEmbeddingTestExtension_mul hj,
    integral_openEmbeddingTestExtension_mul hl, hm]
  simp only [LinearMap.comp_apply, hA]

include hm in
private theorem compare_traces {k d : ℕ} (e : (Fin k → V) ≃ₗ[ℂ] (Fin d → W))
    (he : ∀ s (v : Fin k → V) i, e (fun t => π (j s) (v t)) i = ρ (l s) (e v i))
    (f : SchwartzBruhat S) :
    (k : ℂ) * Character.distribution μ π hπ (openEmbeddingTestExtension hj f) =
    (d : ℂ) * Character.distribution ν ρ hρ (openEmbeddingTestExtension hl f) := by
  let T := Character.finiteRankIntegratedAction μ π hπ (openEmbeddingTestExtension hj f)
  let R := Character.finiteRankIntegratedAction ν ρ hρ (openEmbeddingTestExtension hl f)
  obtain ⟨X, hX, hx⟩ := copies k T
  obtain ⟨Y, hY, hy⟩ := copies d R
  have hsingle (t : Fin k) (v : V) : e (X.val (Pi.single t v)) = Y.val (e (Pi.single t v)) := by
    funext i
    rw [hY]
    have hxv : X.val (Pi.single t v) = Pi.single t (T.val v) := by
      funext a
      rw [hX]
      exact LinearMap.apply_single (fun _ : Fin k => T.val) t a v
    rw [hxv]
    let A : V →ₗ[ℂ] W := (LinearMap.proj i).comp
      (e.toLinearMap.comp (LinearMap.single ℂ (fun _ : Fin k => V) t))
    refine entry π hπ ρ hρ hj hl μ ν hm A ?_ f v
    intro s w
    have h := he s (Pi.single t w) i
    have hh : (fun a => π (j s) ((Pi.single t w : Fin k → V) a)) = Pi.single t (π (j s) w) :=
      funext fun a => LinearMap.apply_single (fun _ : Fin k => π (j s)) t a w
    rw [hh] at h
    exact h
  have hconj : FiniteRankEnd.conjugate e X = Y := by
    apply Subtype.ext
    apply LinearMap.ext
    intro w
    obtain ⟨v, rfl⟩ := e.surjective w
    rw [FiniteRankEnd.conjugate_apply, e.symm_apply_apply]
    have hv : (∑ i, (Pi.single i (v i) : Fin k → V)) = v := LinearMap.sum_single_apply (fun _ : Fin k => V) v
    rw [← hv, map_sum, map_sum, map_sum, map_sum]
    exact Finset.sum_congr rfl fun i _ => hsingle i (v i)
  change (k : ℂ) * FiniteRankEnd.trace T = d * FiniteRankEnd.trace R
  rw [← hx, ← hy, ← hconj, FiniteRankEnd.trace_conjugate]

end Tests

variable {S : Type} [Group S] [TopologicalSpace S] [IsTopologicalGroup S] [LocallyCompactSpace S]
  [SecondCountableTopology S]

omit [T2Space H] [TotallyDisconnectedSpace H] in
private theorem match_measure [MeasurableSpace S] [BorelSpace S] [MeasurableSpace H] [BorelSpace H]
    (i : S →* H) (hi : IsOpenEmbedding i) (x : H) (μ : Measure S) [μ.IsHaarMeasure] :
    ∃ ν : Measure H, ν.IsHaarMeasure ∧ μ = ν.comap (translatedCosetEmbedding i x) := by
  let ν : Measure H := Measure.haar
  let l := translatedCosetEmbedding i x
  have : (ν.comap l).IsHaarMeasure := isHaarMeasure_comap_translatedCoset i hi x ν
  let c := Measure.haarScalarFactor μ (ν.comap l)
  have hc : c ≠ 0 := (Measure.haarScalarFactor_pos_of_isHaarMeasure μ (ν.comap l)).ne'
  refine ⟨(c : ℝ≥0∞) • ν, Measure.IsHaarMeasure.smul ν (by exact_mod_cast hc) ENNReal.coe_ne_top, ?_⟩
  rw [Measure.comap_smul, Measure.coe_nnreal_smul]
  exact Measure.isMulLeftInvariant_eq_smul μ (ν.comap l)

/-- On corresponding right cosets, a pointwise intertwiner on finite copies transfers
an ordinary character value with the ratio of the two copy numbers. -/
theorem transfer (i : S →* G) (hi : IsOpenEmbedding i) (b : S →* H) (hb : IsOpenEmbedding b)
    (x : G) (y : H) {k d : ℕ} (hk : 0 < k) (e : (Fin k → V) ≃ₗ[ℂ] (Fin d → W))
    (he : ∀ s (v : Fin k → V) a, e (fun t => π (i s * x) (v t)) a = ρ (b s * y) (e v a))
    (m : ℝ) (hm : (k : ℝ) * m = d) {c : ℂ} (h : HasCharacterValue ρ hρ y c) :
    HasCharacterValue π hπ x (m * c) := by
  let _ : MeasurableSpace G := borel G
  have _ : BorelSpace G := ⟨rfl⟩
  let _ : MeasurableSpace H := borel H
  have _ : BorelSpace H := ⟨rfl⟩
  let _ : MeasurableSpace S := borel S
  have _ : BorelSpace S := ⟨rfl⟩
  intro μ _
  let j := translatedCosetEmbedding i x
  let l := translatedCosetEmbedding b y
  have hj : IsOpenEmbedding j := isOpenEmbedding_translatedCoset i hi x
  have hl : IsOpenEmbedding l := isOpenEmbedding_translatedCoset b hb y
  have : (μ.comap j).IsHaarMeasure := isHaarMeasure_comap_translatedCoset i hi x μ
  obtain ⟨ν, hν, hμ⟩ := match_measure b hb y (μ.comap j)
  have hv : HasLocalValue ν (Character.distribution ν ρ hρ) (l 1) c := by
    simpa only [l, translatedCosetEmbedding, map_one, one_mul] using h ν
  obtain ⟨N, hN, hx, hval⟩ := HasLocalValue.comp_openEmbeddingTestExtension hl hv
  have hj1 : j 1 = x := by simp [j, translatedCosetEmbedding]
  rw [← hj1]
  refine hasLocalValue_of_openEmbeddingTestExtension hj (Θ' :=
    (Character.distribution μ π hπ).comp (openEmbeddingTestExtension hj)) isOpen_univ
    (fun _ _ => rfl) (Set.mem_univ _) ⟨N, hN, hx, fun f hf => ?_⟩
  apply mul_left_cancel₀ (show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne')
  have hm' : (k : ℂ) * m = d := by exact_mod_cast hm
  have hf' := hval f hf
  rw [LinearMap.comp_apply] at hf' ⊢
  rw [compare_traces π hπ ρ hρ hj hl μ ν hμ e he f, hf', hμ, ← hm']
  ring

/-- Transfer along a continuous open homomorphism on an open subgroup when it is
injective on a further open subgroup. Only the latter is used to compare tests. -/
theorem transfer_subgroup [SecondCountableTopology H] (N : Subgroup H) (hN : IsOpen (N : Set H))
    (φ : N →* G) (hc : Continuous φ) (ho : IsOpenMap φ)
    (U : Subgroup N) (hu : IsOpen (U : Set N)) (hi : Function.Injective (φ.comp U.subtype))
    {k d : ℕ} (hk : 0 < k)
    (e : (Clifford.piRepresentation fun _ : Fin k => π.comp φ).Equiv
      (Clifford.piRepresentation fun _ : Fin d => ρ.comp N.subtype))
    (m : ℝ) (hm : (k : ℝ) * m = d) (y : N) {c : ℂ} (h : HasCharacterValue ρ hρ y.val c) :
    HasCharacterValue π hπ (φ y) (m * c) := by
  have : LocallyCompactSpace N := hN.locallyCompactSpace
  have : LocallyCompactSpace U := hu.locallyCompactSpace
  have : SecondCountableTopology N := hN.isOpenEmbedding_subtypeVal.toIsEmbedding.secondCountableTopology
  have : SecondCountableTopology U := hu.isOpenEmbedding_subtypeVal.toIsEmbedding.secondCountableTopology
  have hφ : IsOpenEmbedding (φ.comp U.subtype) :=
    .of_continuous_injective_isOpenMap (hc.comp continuous_subtype_val) hi
      (ho.comp hu.isOpenEmbedding_subtypeVal.isOpenMap)
  refine transfer π hπ ρ hρ _ hφ (N.subtype.comp U.subtype)
    (hN.isOpenEmbedding_subtypeVal.comp hu.isOpenEmbedding_subtypeVal) _ _ hk
    e.toLinearEquiv ?_ m hm h
  intro s v a
  change e.toLinearEquiv (fun t => π (φ s.val * φ y) (v t)) a =
    ρ (N.subtype s.val * N.subtype y) (e.toLinearEquiv v a)
  rw [← map_mul, ← map_mul]
  exact congrFun (e.toIntertwiningMap.isIntertwining _ _ (s.val * y) v) a

end Langlands.KazhdanPatterson.TensorCharacter

import Langlands.Covering.KazhdanPatterson.KPTamePairExpansionStatement
import Langlands.Covering.KazhdanPatterson.KPRankTwoTamePowerActionProof
import Langlands.Covering.KazhdanPatterson.KPTraceFiniteCoordinates
import Langlands.Covering.KazhdanPatterson.KPDiscreteSphericalComponentProof

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 6400000
set_option Elab.async false

namespace Langlands.KazhdanPatterson

open _root_.MeasureTheory Langlands.Global NumberField IsDedekindDomain KTheory
open GlobalClassFieldTheory.Reciprocity Langlands.Analysis Langlands.Analysis.OperatorIdeals
open RankTwoMoments KPTraceCoverData Langlands.Unramified

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

open Filter

/-- A fixed genuine discrete subspace can be included in the domain of the
outside pair assignment after removing finitely many places. -/
theorem KPTraceCoverData.eventually_tameFixed {K : Type} [Field K] [NumberField K]
    {n : ℕ} [NeZero n] {hζ : (primitiveRoots n K).Nonempty} {r : ℕ} {c : ℤ}
    (C : KPTraceCoverData hζ (r+1) c) :
    letI := C.topology
    ∀ {ν : Measure (KPAutomorphicQuotient C.datum C.rationalLift)}
      (hν : IsKPQuotientRightInvariant C.datum C.rationalLift ν) [IsFiniteMeasure ν]
      (X : Submodule ℂ (Lp ℂ 2 ν)), IsKPDiscreteAutomorphicRepresentation ν hν C.ε.val X →
    ∀ᶠ v : HeightOneSpectrum (𝓞 K) in cofinite,
      ∃ hv : (Sum.inl v : KTheory.NumberFieldPlace K) ∈ kpNumberFieldTamePlaces (K := K) n,
        C.tameFixed v hv hν X := by
  let := C.topology
  have := C.group
  intro ν hν hf X hX
  filter_upwards [kpDiscreteSphericalComponent K n hζ r c C.hc C.ρ C.J C.hJ C.s C.hs C.hcoeff
    C.hTor C.levels C.proj ν hν hf X hX.2.2.1] with v hv
  let D := C.tameSplit v hv.1
  let := D.topology
  obtain ⟨U, _, _, π, ha, hi, his, _⟩ := C.exists_tameTraceModel v hv.1 ν hν hf X hX
  have hne := (hv.2 D (C.isHomeomorph_twisted v D)).2.2 U π ha.1 his
  obtain ⟨x, hx, hn⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  obtain ⟨T, ⟨hT, hτ⟩, hT₀⟩ := his.1
  let j := kpFinitePlaceTwistedAdelicEmbedding hζ v c C.hc C.ρ C.hJ C.s C.hs
  let F : π.IntertwiningMap (MonoidHom.comp (kpL2RightAction ν hν) j) :=
    ⟨T, fun a => LinearMap.ext (hτ a)⟩
  have hinj : Function.Injective T := (Representation.IsIrreducible.injective_or_eq_zero F).resolve_right
    fun he => hT₀ (congrArg Representation.IntertwiningMap.toLinearMap he)
  refine ⟨hv.1, T x, hT x, fun he => hn (hinj (he.trans (map_zero T).symm)), ?_⟩
  intro g hg
  rw [← hτ]
  apply congrArg T
  exact hx ⟨g, C.traceLocalEquiv v g, (C.traceLocalEquiv_level v hv.1 g).mpr hg,
    (C.traceLocalEquiv v).symm_apply_apply g⟩


/-- The outside pair choice is independent of the decomposition. The trace bound
only uses a single test witnessing membership in the support. -/
theorem kpTamePairExpansion : KPTamePairExpansionStatement := by
  classical
  intro K _ _ _ n _ hζ C V W σ₀ hv top ν hν hfin G S tg htg t₂ sc ms bs μ hμ F ϖ q
    j hc U hU f π source u good realizes
  constructor
  · have localPair (X) (hX : good X) (w : W) : ∃ z, source X w z ∧
        RankTwoTameScalars (CompletionPadic.padicField w.val) (u X w) (q w) z := by
      obtain ⟨z, he, hz⟩ := C.exists_tameOutside w.val (hv w) hν (μ w) X hX.1 (hX.2 w)
      exact ⟨z, he, hz kpRankTwoTamePowerAction⟩
    refine ⟨fun X w => if h : good X then (localPair X h w).choose else 1, ?_⟩
    intro X hX w
    simp only [dite_eq_left hX]
    exact (localPair X hX w).choose_spec
  intro z hz B hB ho hd P t s
  have supported (i : s) : i.val ∈ B ∧ good i.val := by
    obtain ⟨T, ⟨_, _, hg, hf⟩, hn⟩ := i.property
    obtain ⟨hm, hg'⟩ := kpDiscreteTraceWeight_support hB hg hn
    obtain ⟨x, hx, hnz, hfix⟩ := kpDiscreteTraceWeight_fixed hν j U hB hg hf hn
    exact ⟨hm, hg', fun w => ⟨x, hx, hnz, hfix w⟩⟩
  have hs (i : s) (w : W) := hz i.val (supported i).2 w
  have hq (w : W) : 0 < q w := Nat.zero_lt_of_lt (F w).residueCardinality_gt_one
  refine ⟨supported, fun _ => Iff.rfl, ?_, ?_⟩
  · refine ⟨fun w => (∫ g, ‖f w 1 g‖ ∂μ w) / Real.sqrt (q w), fun i w =>
      ⟨(hs i w).1, (hs i w).2.1, ?_⟩⟩
    obtain ⟨T, ⟨hT, hr, hg, hf⟩, hn⟩ := i.property
    have hb := (C.tameWordTrace V hv hν μ ϖ hB ho hd hT hr hg hf).1 i.val hn w 1
    have he : standardHeckeScalar (CompletionPadic.padicField w.val) (u i.val w) 1 =
        (Real.sqrt (q w) : ℂ) * RankTwoMoments.trace (z i.val w) := (hs i w).2.2.1
    apply (le_div_iff₀ (Real.sqrt_pos.mpr (by exact_mod_cast hq w : (0 : ℝ) < q w))).mpr
    rw [mul_comm, ← Real.norm_of_nonneg (Real.sqrt_nonneg (q w)), ← Complex.norm_real,
      ← norm_mul, ← he]
    exact hb
  · intro T hT
    have hsub : Function.support (kpDiscreteTraceWeight B T) ⊆ s := fun _ h => ⟨T, hT, h⟩
    obtain ⟨hT, hr, hg, hf⟩ := hT
    have ht := (C.tameWordTrace V hv hν μ ϖ hB ho hd hT hr hg hf).2
    have hw (l : List (W × ℕ × ℤ)) : HasSum
        (fun i : s => word l (z i.val) * kpDiscreteTraceWeight B T i.val) (t T l) :=
      hasSum_tameWords (u := u) (z := fun i => z i.val) hq hsub (fun i w => (hs i w).2) l
        (ht (tameLetters l))
    exact ⟨by simpa [word] using (hw []).summable, hw⟩

end Langlands.KazhdanPatterson

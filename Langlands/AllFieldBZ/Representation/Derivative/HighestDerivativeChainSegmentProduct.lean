import Langlands.AllFieldBZ.Representation.Derivative.HighestDerivativeChain
import Langlands.AllFieldBZ.Representation.Classification.OrderedSegmentProductSocleProof
import Langlands.AllFieldBZ.Representation.Classification.SegmentProductOrderedAssembly
import Langlands.AllFieldBZ.Representation.Classification.TwoSupercuspidalProductDualTwist
import Langlands.AllFieldBZ.Representation.Derivative.MirabolicHighestDerivativePairingProof
import Langlands.AllFieldBZ.Representation.Derivative.GeneralLinearDerivativeExactnessProof
import Langlands.AllFieldBZ.Representation.Derivative.LevelCalculus

/-!
# Derivative chains inside products of segment socles over local fields

Let `c` be a precedence-ordered product `⟨Δ_1⟩ × ⋯ × ⟨Δ_r⟩` of segment socles on
`GL_n` over a nonarchimedean local field of any characteristic, with multisegment `a`.
Write `k = ∑ rank Δ_i`.

* `segmentProduct_step`: the order-`k` derivative of `c` is the product for `a⁻`,
  higher derivatives vanish, and every nonzero subrepresentation of `c` has a nonzero
  order-`k` derivative (Zelevinsky 1980, Theorem 6.2 and §6.6).
* `not_derivativeChain_of_quotient`: if `V ⊆ c` and `K ⊆ V` is nonzero, the chain of
  derivatives of `V / K` along `levelSequence a` dies.
* `derivativeChain_of_pairing`: if a nonzero `A ⊆ c` pairs invariantly with `B`,
  nondegenerately in `A`, then the chain of derivatives of `B` along `levelSequence a`
  survives (iterating Bernstein–Zelevinsky 1977, Proposition 3.8).
* `levelSequence_eq_of_chains`: if `A ⊆ c` and `B ⊆ d` for two such products, the chain
  of `A` along the level sequence of `d` survives, and the chain of `B` along the level
  sequence of `c` survives, then the two level sequences are equal.

See the paired Markdown.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false

open CategoryTheory

open scoped NNReal

namespace Langlands.AllFieldBZ.Derivative.HighestDerivativeChain

open Langlands.GeneralLinear Langlands.HarmonicAnalysis LocalFieldPackage.TopologicalData
open Langlands.AllFieldBZ.Classification
open Langlands.AllFieldBZ.Classification.MirabolicDerivativeContragredient
open Langlands.AllFieldBZ.Derivative.CharacterTwist
open Langlands.Derivative.LevelCalculus (IsShortExact isShortExact_map map_injective_of_exact
  iso_hom_injective subsingleton_of_injective nontrivial_iff_of_iso)

universe uF uV

section Datum

variable {F : LocalFieldPackage.{uF}} {T : F.TopologicalData}

/-- The total rank of the multisegment of a datum is the sum of the segment ranks. -/
theorem multisegment_map_rank_sum {n : ℕ} (c : SegmentProductDatum.{uV, uF} T n) :
    (c.multisegment.map Segment.rank).sum = ∑ i, (c.segments i).rank := by
  simp [SegmentProductDatum.multisegment, List.sum_ofFn]

/-- A datum with a nonempty multisegment lives on a group of positive rank. -/
theorem pos_of_multisegment_ne_zero {n : ℕ} (c : SegmentProductDatum.{uV, uF} T n)
    (h : c.multisegment ≠ 0) : 0 < n := by
  obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero h
  obtain ⟨i, rfl⟩ : Δ ∈ Set.range c.segments := List.mem_ofFn.mp hΔ
  rw [← c.degree_sum]
  exact lt_of_lt_of_le (c.segments i).degree_pos
    (Finset.single_le_sum (f := fun j => (c.segments j).degree) (fun j _ => Nat.zero_le _)
      (Finset.mem_univ i))

/-- A datum with an empty multisegment lives on `GL_0`. -/
theorem eq_zero_of_multisegment_eq_zero {n : ℕ} (c : SegmentProductDatum.{uV, uF} T n)
    (h : c.multisegment = 0) : n = 0 := by
  have hl : c.length = 0 := by
    have := congrArg Multiset.card h
    simpa [SegmentProductDatum.multisegment] using this
  rw [← c.degree_sum]
  apply Finset.sum_eq_zero
  intro i _
  exact absurd i.2 (by omega)

end Datum

variable (F : LocalFieldPackage.{uF}) (T : F.TopologicalData)

/-- One derivative step for a precedence-ordered product of segment socles. For
`k = ∑ rank Δ_i`, the order-`k` derivative of the product is the product for the
truncated multisegment, all higher derivatives vanish, and every nonzero subrepresentation
has a nonzero order-`k` derivative. -/
theorem segmentProduct_step (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology)
    {n : ℕ} (c : SegmentProductDatum.{uV, uF} T n)
    (ho : c.IsPrecedenceOrdered) (hs : c.HasSegmentSocles) (hc : c.multisegment ≠ 0)
    (k : ℕ) (hkdef : k = (c.multisegment.map Segment.rank).sum) :
    letI := T.topology
    ∃ (hk : 0 < k ∧ k ≤ n) (c' : SegmentProductDatum.{uV, uF} T (n - k)),
      c'.IsPrecedenceOrdered ∧ c'.HasSegmentSocles ∧
      c'.multisegment = c.multisegment.filterMap SegmentContentShift.lower ∧
      Nonempty ((generalLinearDerivative.{uF, max uF uV} T ψ n k hk.2).obj c.induced ≅
        c'.induced) ∧
      (∀ (j : ℕ) (hj : j ≤ n), k < j →
        Subsingleton ((generalLinearDerivative.{uF, max uF uV} T ψ n j hj).obj c.induced)) ∧
      ∀ (V : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)) (f : V ⟶ c.induced),
        Function.Injective (SmoothRep.hom f) → Nontrivial V →
          Nontrivial ((generalLinearDerivative.{uF, max uF uV} T ψ n k hk.2).obj V) := by
  let := T.topology
  have hn := pos_of_multisegment_ne_zero c hc
  obtain ⟨M, rfl⟩ : ∃ M, n = M + 1 := ⟨n - 1, by omega⟩
  rw [multisegment_map_rank_sum] at hkdef
  subst hkdef
  have hk : ∑ i, (c.segments i).rank ≤ M + 1 :=
    calc
      ∑ i, (c.segments i).rank ≤ ∑ i, (c.segments i).degree := Finset.sum_le_sum fun i _ =>
        Nat.le_mul_of_pos_left _ (c.segments i).length_pos
      _ = M + 1 := c.degree_sum
  have hkpos : 0 < ∑ i, (c.segments i).rank := by
    obtain ⟨Δ, hΔ⟩ := Multiset.exists_mem_of_ne_zero hc
    obtain ⟨i, -⟩ : Δ ∈ Set.range c.segments := List.mem_ofFn.mp hΔ
    exact Finset.sum_pos (fun j _ => (c.segments j).rank_pos) ⟨i, Finset.mem_univ i⟩
  have hk' : 0 < ∑ i, (c.segments i).rank ∧ ∑ i, (c.segments i).rank ≤ M + 1 :=
    ⟨hkpos, hk⟩
  obtain ⟨hvan, ⟨c', hlist, hs', ⟨e⟩⟩, -⟩ :=
    segmentSocleProductHighestDerivative.{uF, uV} F T ψ (M + 1) c hs _ hk rfl
  change List.ofFn c'.segments =
    (List.ofFn c.segments).filterMap SegmentContentShift.lower at hlist
  have hfree := cuspidalIntegralTwistFreeness.{uF, uV} T
  have ho' : c'.IsPrecedenceOrdered := by
    apply (isPrecedenceOrdered_iff_list c'.segments).mpr
    rw [hlist]
    exact precedenceOrderedList_filterMap_lower hfree (List.ofFn c.segments)
      ((isPrecedenceOrdered_iff_list c.segments).mp ho)
  have hms : c'.multisegment = c.multisegment.filterMap SegmentContentShift.lower := by
    unfold SegmentProductDatum.multisegment
    rw [hlist, Multiset.filterMap_coe]
  -- Homogeneity of the restricted product (Ze80 Thm 6.2).
  have hhom : IsHomogeneous T ψ ((generalLinearRestriction T M).obj c.induced) :=
    segmentSocleProductHomogeneity.{uF, uV} F T ψ M c hs
      (precedenceOrdered_endpointSeparated hfree c.segments ho)
  have hlevX : level T ψ ((generalLinearRestriction T M).obj c.induced) =
      ∑ i, (c.segments i).rank := by
    rw [level_eq_iff T ψ hkpos]
    refine ⟨hk, ?_, ?_⟩
    · rw [hasNonzeroDerivative_iff T ψ hk', mirabolicDerivativeOfOrder_restriction,
        nontrivial_iff_of_iso e]
      exact segmentSocleProduct_nontrivial T c' hs'
    · intro m hkm hm hnz
      rw [hasNonzeroDerivative_iff T ψ ⟨by omega, hm⟩,
        mirabolicDerivativeOfOrder_restriction] at hnz
      exact (not_nontrivial_iff_subsingleton.mpr (hvan m hm hkm)) hnz
  refine ⟨hk', c', ho', hs', hms, ⟨e⟩, hvan, ?_⟩
  intro V f hf hV
  have hfR : Function.Injective (SmoothRep.hom ((generalLinearRestriction T M).map f)) :=
    map_injective_of_exact
      (generalLinearRestriction_mapsShortExact.{uF, max uF uV} F T M) f hf
  have hVR : Nontrivial ((generalLinearRestriction T M).obj V) := hV
  have hlev := LevelCalculus.level_eq_of_isHomogeneous T ψ hhom _ hfR hVR
  have hVk := ((level_eq_iff T ψ hkpos _).mp (hlev.trans hlevX)).2.1
  rwa [hasNonzeroDerivative_iff T ψ hk', mirabolicDerivativeOfOrder_restriction] at hVk

/-- Quotients by nonzero subrepresentations lose the derivative chain. If `V` embeds in a
precedence-ordered product `c` of segment socles and `K → V → W` is short exact with
`K` nonzero, then the derivative chain of `W` along `levelSequence c.multisegment`
fails. -/
theorem not_derivativeChain_of_quotient
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    letI := T.topology
    ∀ (n : ℕ) (c : SegmentProductDatum.{uV, uF} T n),
      c.IsPrecedenceOrdered → c.HasSegmentSocles →
      ∀ {K V W : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
        (f : V ⟶ c.induced), Function.Injective (SmoothRep.hom f) →
        ∀ (i : K ⟶ V) (q : V ⟶ W), IsShortExact i q → Nontrivial K →
          ¬ DerivativeChain T ψ (levelSequence c.multisegment) n W := by
  let := T.topology
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c ho hs K V W f hf i q hiq hK
  by_cases hc : c.multisegment = 0
  · rw [hc, levelSequence_zero, derivativeChain_nil, not_nontrivial_iff_subsingleton]
    have hn0 := eq_zero_of_multisegment_eq_zero c hc
    subst hn0
    have h1 := SegmentProductOrderedAssembly.finrank_zeroDatum c
    have hfin : FiniteDimensional ℂ c.induced := Module.finite_of_finrank_eq_succ h1
    have hVfin : FiniteDimensional ℂ V :=
      Module.Finite.of_injective (SmoothRep.hom f).toLinearMap hf
    have hKfin : FiniteDimensional ℂ K :=
      Module.Finite.of_injective (SmoothRep.hom i).toLinearMap hiq.injective
    have hV1 : Module.finrank ℂ V ≤ 1 :=
      h1 ▸ LinearMap.finrank_le_finrank_of_injective (f := (SmoothRep.hom f).toLinearMap) hf
    have hK1 : 0 < Module.finrank ℂ K := Module.finrank_pos
    have hKV : Module.finrank ℂ K ≤ Module.finrank ℂ V :=
      LinearMap.finrank_le_finrank_of_injective (f := (SmoothRep.hom i).toLinearMap)
        hiq.injective
    have hrange : LinearMap.range (SmoothRep.hom i).toLinearMap = ⊤ := by
      apply Submodule.eq_top_of_finrank_eq
      rw [LinearMap.finrank_range_of_inj hiq.injective]
      omega
    have hzero : ∀ w : W, w = 0 := by
      intro w
      obtain ⟨v, rfl⟩ := hiq.surjective w
      have hv : v ∈ LinearMap.ker (SmoothRep.hom q).toLinearMap := by
        rw [← hiq.exact, hrange]
        exact Submodule.mem_top
      exact hv
    exact ⟨fun a b => (hzero a).trans (hzero b).symm⟩
  · obtain ⟨hk, c', ho', hs', hms, ⟨e⟩, -, hnt⟩ :=
      segmentProduct_step F T ψ c ho hs hc _ rfl
    rw [levelSequence_eq_cons hc, ← hms, derivativeChain_cons]
    rintro ⟨_, hch⟩
    have hex := generalLinearDerivativeExactness.{uF, max uF uV} F T ψ n _ hk.2
    have hs2 := isShortExact_map hex hiq
    have hfD : Function.Injective (SmoothRep.hom
        ((generalLinearDerivative.{uF, max uF uV} T ψ n _ hk.2).map f ≫ e.hom)) :=
      (iso_hom_injective e).comp (map_injective_of_exact hex f hf)
    have hKD := hnt K (i ≫ f) (hf.comp hiq.injective) hK
    exact ih _ (by omega) c' ho' hs' _ hfD _ _ hs2 hKD hch

/-- Invariant pairings propagate the derivative chain. If a nonzero `A` embeds in a
precedence-ordered product `c` of segment socles and pairs invariantly with `B`,
nondegenerately in `A`, then the derivative chain of `B` along
`levelSequence c.multisegment` holds. -/
theorem derivativeChain_of_pairing
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    letI := T.topology
    ∀ (n : ℕ) (c : SegmentProductDatum.{uV, uF} T n),
      c.IsPrecedenceOrdered → c.HasSegmentSocles →
      ∀ {A B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
        (f : A ⟶ c.induced), Function.Injective (SmoothRep.hom f) → Nontrivial A →
        ∀ γ : InvariantBilinear.forms A.representation B.representation (fun _ => (1 : ℂ)),
          (∀ a : A, (∀ b : B, γ.val a b = 0) → a = 0) →
          DerivativeChain T ψ (levelSequence c.multisegment) n B := by
  let := T.topology
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c ho hs A B f hf hA γ hγ
  by_cases hc : c.multisegment = 0
  · rw [hc, levelSequence_zero, derivativeChain_nil]
    obtain ⟨a, ha⟩ := exists_ne (0 : A)
    obtain ⟨b, hb⟩ : ∃ b, γ.val a b ≠ 0 := by
      by_contra! H
      exact ha (hγ a H)
    exact ⟨b, 0, fun h => hb (by rw [h, map_zero])⟩
  · obtain ⟨k, hkdef⟩ : ∃ k, k = (c.multisegment.map Segment.rank).sum := ⟨_, rfl⟩
    obtain ⟨hk, c', ho', hs', hms, ⟨e⟩, hvan, hnt⟩ :=
      segmentProduct_step F T ψ c ho hs hc k hkdef
    have hn := pos_of_multisegment_ne_zero c hc
    obtain ⟨N, rfl⟩ : ∃ N, n = N + 1 := ⟨n - 1, by omega⟩
    let η := ProductDualTwist.absCharacter F T
    rw [levelSequence_eq_cons hc, ← hkdef, ← hms,
      ← derivativeChain_twist_iff T ψ η _ B, derivativeChain_cons]
    refine ⟨hk, ?_⟩
    let B₁ := B.twist (determinantCharacter T η (N + 1))
      (isOpen_ker_determinantCharacter T η (N + 1))
    -- The `|det|`-covariant pairing of the mirabolic restrictions.
    let β : InvariantBilinear.forms ((generalLinearRestriction T N).obj A).representation
        ((generalLinearRestriction T N).obj B₁).representation
        (fun g => ((((T.determinantNorm (N + 1)) g.val : ℝ≥0) : ℝ) : ℂ)) :=
      ⟨γ.val, fun g a b => by
        change γ.val (A.representation g.val a)
            ((realPowerCharacter T.normalizedAbsUnits 1 (GeneralLinear.determinant g.val) : ℂ) •
              B.representation g.val b) = _
        rw [map_smul, smul_eq_mul, γ.property g.val a b]
        simp only [one_mul, coe_realPowerCharacter, Real.rpow_one]
        rfl⟩
    have hDex : ∀ (j : ℕ) (hj : j ≤ N + 1), Langlands.Derivative.Mirabolic.MapsShortExactIntertwiners
        (generalLinearDerivative.{uF, max uF uV} T ψ (N + 1) j hj) :=
      fun j hj => generalLinearDerivativeExactness.{uF, max uF uV} F T ψ (N + 1) j hj
    have hAnt : Nontrivial ((mirabolicDerivativeOfOrder T ψ N k hk).obj
        ((generalLinearRestriction T N).obj A)) := by
      rw [mirabolicDerivativeOfOrder_restriction]
      exact hnt A f hf hA
    have hAvan : ∀ (j : ℕ) (hj : 0 < j ∧ j ≤ N + 1), k < j →
        Subsingleton ((mirabolicDerivativeOfOrder T ψ N j hj).obj
          ((generalLinearRestriction T N).obj A)) := by
      intro j hj hkj
      rw [mirabolicDerivativeOfOrder_restriction]
      have := hvan j hj.2 hkj
      exact subsingleton_of_injective _ (map_injective_of_exact (hDex j hj.2) f hf)
    have key : ∃ γ' : InvariantBilinear.forms
        ((generalLinearDerivative.{uF, max uF uV} T ψ (N + 1) k hk.2).obj A).representation
        ((generalLinearDerivative.{uF, max uF uV} T ψ (N + 1) k hk.2).obj B₁).representation
        (fun _ => (1 : ℂ)),
        ∀ v, (∀ w, γ'.val v w = 0) → v = 0 := by
      rw [← mirabolicDerivativeOfOrder_restriction ψ N k hk A,
        ← mirabolicDerivativeOfOrder_restriction ψ N k hk B₁]
      exact mirabolicHighestDerivativePairing.{uF, max uF uV, max uF uV} F T ψ N _ _ k hk
        hAnt hAvan β (fun a ha => hγ a ha)
    obtain ⟨γ', hγ'⟩ := key
    have hfD : Function.Injective (SmoothRep.hom
        ((generalLinearDerivative.{uF, max uF uV} T ψ (N + 1) k hk.2).map f ≫ e.hom)) :=
      (iso_hom_injective e).comp (map_injective_of_exact (hDex k hk.2) f hf)
    exact ih _ (by omega) c' ho' hs' _ hfD (hnt A f hf hA) γ' hγ'

/-- Two precedence-ordered products of segment socles whose level sequences control each
other's subrepresentations have equal level sequences. If `A` embeds in `c` and carries
the derivative chain along the level sequence of `d`, and `B` embeds in `d` and carries
the derivative chain along the level sequence of `c`, then the two level sequences agree. -/
theorem levelSequence_eq_of_chains
    (ψ : @UnitaryAdditiveCharacter F.Carrier _ T.topology) :
    letI := T.topology
    ∀ (n : ℕ) (c d : SegmentProductDatum.{uV, uF} T n),
      c.IsPrecedenceOrdered → c.HasSegmentSocles →
      d.IsPrecedenceOrdered → d.HasSegmentSocles →
      ∀ {A B : SmoothRep.{0, uF, max uF uV} ℂ (GeneralLinear n F.Carrier)}
        (f : A ⟶ c.induced), Function.Injective (SmoothRep.hom f) →
        ∀ (g : B ⟶ d.induced), Function.Injective (SmoothRep.hom g) →
          DerivativeChain T ψ (levelSequence d.multisegment) n A →
          DerivativeChain T ψ (levelSequence c.multisegment) n B →
          levelSequence c.multisegment = levelSequence d.multisegment := by
  let := T.topology
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
  intro c d hoc hsc hod hsd A B f hf g hg hA hB
  by_cases hc : c.multisegment = 0
  · by_cases hd : d.multisegment = 0
    · rw [hc, hd]
    · exact absurd (eq_zero_of_multisegment_eq_zero c hc)
        (pos_of_multisegment_ne_zero d hd).ne'
  by_cases hd : d.multisegment = 0
  · exact absurd (eq_zero_of_multisegment_eq_zero d hd) (pos_of_multisegment_ne_zero c hc).ne'
  obtain ⟨k, hk⟩ : ∃ k, k = (c.multisegment.map Segment.rank).sum := ⟨_, rfl⟩
  obtain ⟨l, hl⟩ : ∃ l, l = (d.multisegment.map Segment.rank).sum := ⟨_, rfl⟩
  obtain ⟨hkc, c', hoc', hsc', hcms, ⟨ec⟩, hvanc, -⟩ := segmentProduct_step F T ψ c hoc hsc hc k hk
  obtain ⟨hld, d', hod', hsd', hdms, ⟨ed⟩, hvand, -⟩ := segmentProduct_step F T ψ d hod hsd hd l hl
  rw [levelSequence_eq_cons hd, ← hl, ← hdms, derivativeChain_cons] at hA
  rw [levelSequence_eq_cons hc, ← hk, ← hcms, derivativeChain_cons] at hB
  obtain ⟨hlA, hA'⟩ := hA
  obtain ⟨hkB, hB'⟩ := hB
  -- The heads agree: a derivative above the total rank kills every subrepresentation.
  have hkl : k = l := by
    apply le_antisymm
    · by_contra! h
      have := hvand k hkB.2 h
      have hinj := map_injective_of_exact
        (generalLinearDerivativeExactness.{uF, max uF uV} F T ψ n k hkB.2) g hg
      have := hinj.subsingleton
      exact (not_subsingleton_iff_nontrivial.mpr
        (nontrivial_of_derivativeChain T ψ _ _ hB')) this
    · by_contra! h
      have := hvanc l hlA.2 h
      have hinj := map_injective_of_exact
        (generalLinearDerivativeExactness.{uF, max uF uV} F T ψ n l hlA.2) f hf
      have := hinj.subsingleton
      exact (not_subsingleton_iff_nontrivial.mpr
        (nontrivial_of_derivativeChain T ψ _ _ hA')) this
  rw [levelSequence_eq_cons hc, levelSequence_eq_cons hd, ← hk, ← hl, ← hcms, ← hdms]
  subst hkl
  congr 1
  have hDex := generalLinearDerivativeExactness.{uF, max uF uV} F T ψ n k hkc.2
  exact ih (n - k) (by omega) c' d' hoc' hsc' hod' hsd'
    ((generalLinearDerivative.{uF, max uF uV} T ψ n k hkc.2).map f ≫ ec.hom)
    ((iso_hom_injective ec).comp (map_injective_of_exact hDex f hf))
    ((generalLinearDerivative.{uF, max uF uV} T ψ n k hkc.2).map g ≫ ed.hom)
    ((iso_hom_injective ed).comp (map_injective_of_exact hDex g hg)) hA' hB'

end Langlands.AllFieldBZ.Derivative.HighestDerivativeChain

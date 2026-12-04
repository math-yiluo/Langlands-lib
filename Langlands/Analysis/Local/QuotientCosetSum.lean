import Langlands.Analysis.Local.QuotientCosetVolume
import Langlands.TraceFormula.AbstractSimpleWeightedStatement

/-! # Integrals over `H \ G` of right `K`-invariant functions as finite sums

Let `K` be a compact open subgroup of a topological group `G` and `H` a subgroup. A function on
`H \ G` that is invariant under right translation by `K` is constant on the image of each coset
`x K`. If it vanishes outside the images of finitely many cosets `x K` (`x ∈ S`) with pairwise
disjoint images, its integral against a measure `ν` that is finite on compact sets is
`∑_{x ∈ S} φ(H x) ν(image of x K)`. For a quotient measure compatible with `μG` and `μH`
the volume of the image of `x K` is `μG(x K) / μH(H ∩ x K x⁻¹)`. Applied to weighted orbital
integrals this gives the finite sum used for parahoric indicator functions. -/

noncomputable section

open MeasureTheory MeasureTheory.Measure

namespace Langlands.QuotientIntegration

universe uG

section Sets

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (H : Subgroup G)

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The images in `H \ G` of two cosets `x K` and `y K` are equal or disjoint. -/
theorem cosetImage_eq_or_disjoint (K : Subgroup G) (x y : G) :
    cosetImage H K x = cosetImage H K y ∨ Disjoint (cosetImage H K x) (cosetImage H K y) := by
  by_cases h : Disjoint (cosetImage H K x) (cosetImage H K y)
  · exact Or.inr h
  · left
    rw [Set.not_disjoint_iff] at h
    obtain ⟨q, hqx, hqy⟩ := h
    induction q using Quotient.inductionOn with
    | h g =>
      obtain ⟨h₁, hh₁⟩ := (mem_cosetImage_iff K x g).1 hqx
      obtain ⟨h₂, hh₂⟩ := (mem_cosetImage_iff K y g).1 hqy
      ext q
      induction q using Quotient.inductionOn with
      | h g' =>
        rw [mem_cosetImage_iff, mem_cosetImage_iff]
        constructor
        · rintro ⟨h, hh⟩
          refine ⟨h₂ * h₁⁻¹ * h, ?_⟩
          have := K.mul_mem (K.mul_mem hh₂ (K.inv_mem hh₁)) hh
          convert this using 1
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group
        · rintro ⟨h, hh⟩
          refine ⟨h₁ * h₂⁻¹ * h, ?_⟩
          have := K.mul_mem (K.mul_mem hh₁ (K.inv_mem hh₂)) hh
          convert this using 1
          simp only [Subgroup.coe_mul, Subgroup.coe_inv]
          group

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- A function on `H \ G` invariant under right translation by `K` is constant on the image of
`x K`, with value its value at `H x`. -/
theorem apply_eq_of_mem_cosetImage {K : Subgroup G} {φ : LeftQuotient H → ℂ}
    (hφ : ∀ (g : G), ∀ k ∈ K, φ (Quotient.mk _ (g * k)) = φ (Quotient.mk _ g)) {x : G}
    {q : LeftQuotient H} (hq : q ∈ cosetImage H K x) : φ q = φ (Quotient.mk _ x) := by
  obtain ⟨g, hg, rfl⟩ := hq
  have hg' : x * (x⁻¹ * g) = g := by group
  rw [← hg']
  exact hφ x _ hg

theorem isCompact_cosetImage {K : Subgroup G} (hK : IsCompact (K : Set G)) (x : G) :
    IsCompact (cosetImage H K x) :=
  (isCompact_cosetSet hK x).image continuous_quotient_mk'

omit [TopologicalSpace G] [IsTopologicalGroup G] in
theorem mem_cosetImage_self (K : Subgroup G) (x : G) :
    (Quotient.mk _ x : LeftQuotient H) ∈ cosetImage H K x :=
  ⟨x, by
    show x⁻¹ * x ∈ K
    rw [inv_mul_cancel]
    exact K.one_mem, rfl⟩

/-- **Finite covers by cosets.** Let `K` be an open subgroup of `G`, `Q ⊆ G` compact, `P` a
predicate on `G` and `R ⊆ G` such that for every `g ∈ Q` with `P g` the image of `g` in `H \ G`
lies in the image of `x K` for some `x ∈ R`. Then there is a finite `S ⊆ R` such that the images
of the cosets `x K`, `x ∈ S`, are pairwise disjoint and contain the image of every `g ∈ Q` with
`P g`. -/
theorem exists_finset_pairwiseDisjoint_cosetImage {K : Subgroup G} (hKo : IsOpen (K : Set G))
    {Q : Set G} (hQ : IsCompact Q) (P : G → Prop) {R : Set G}
    (hR : ∀ g ∈ Q, P g → ∃ x ∈ R, (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x) :
    ∃ S : Finset G, (S : Set G) ⊆ R ∧ (S : Set G).PairwiseDisjoint (cosetImage H K) ∧
      ∀ g ∈ Q, P g → ∃ x ∈ S, (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x := by
  classical
  obtain ⟨t, -, hcover⟩ := hQ.elim_nhds_subcover (fun y => cosetSet K y) fun y _ =>
    (isOpen_cosetSet hKo y).mem_nhds (by
      show y⁻¹ * y ∈ K
      rw [inv_mul_cancel]
      exact K.one_mem)
  have key : ∀ t : Finset G, ∃ S : Finset G, (S : Set G) ⊆ R ∧
      (S : Set G).PairwiseDisjoint (cosetImage H K) ∧
      ∀ y ∈ t, ∀ g ∈ Q, P g → g ∈ cosetSet K y →
        ∃ x ∈ S, cosetImage H K x = cosetImage H K y := by
    intro t
    induction t using Finset.induction_on with
    | empty => exact ⟨∅, by simp, by simp, by simp⟩
    | insert y t _ ih =>
      obtain ⟨S, hSR, hSd, hSc⟩ := ih
      by_cases hy : ∃ g ∈ Q, P g ∧ g ∈ cosetSet K y
      · obtain ⟨g, hgQ, hgP, hgy⟩ := hy
        obtain ⟨x, hxR, hgx⟩ := hR g hgQ hgP
        have hxy : cosetImage H K x = cosetImage H K y := by
          rcases cosetImage_eq_or_disjoint H K x y with h | h
          · exact h
          · exact absurd (⟨g, hgy, rfl⟩ : (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K y)
              (Set.disjoint_left.1 h hgx)
        by_cases hxS : ∃ z ∈ S, cosetImage H K z = cosetImage H K x
        · refine ⟨S, hSR, hSd, ?_⟩
          intro y' hy' g' hg'Q hg'P hg'y
          rcases Finset.mem_insert.1 hy' with rfl | hy'
          · obtain ⟨z, hzS, hz⟩ := hxS
            exact ⟨z, hzS, hz.trans hxy⟩
          · exact hSc y' hy' g' hg'Q hg'P hg'y
        · refine ⟨insert x S, ?_, ?_, ?_⟩
          · rw [Finset.coe_insert]
            exact Set.insert_subset hxR hSR
          · rw [Finset.coe_insert]
            refine hSd.insert fun z hzS _ => ?_
            rcases cosetImage_eq_or_disjoint H K x z with h | h
            · exact absurd ⟨z, hzS, h.symm⟩ hxS
            · exact h
          · intro y' hy' g' hg'Q hg'P hg'y
            rcases Finset.mem_insert.1 hy' with rfl | hy'
            · exact ⟨x, Finset.mem_insert_self x S, hxy⟩
            · obtain ⟨z, hzS, hz⟩ := hSc y' hy' g' hg'Q hg'P hg'y
              exact ⟨z, Finset.mem_insert_of_mem hzS, hz⟩
      · refine ⟨S, hSR, hSd, ?_⟩
        intro y' hy' g' hg'Q hg'P hg'y
        rcases Finset.mem_insert.1 hy' with rfl | hy'
        · exact absurd ⟨g', hg'Q, hg'P, hg'y⟩ hy
        · exact hSc y' hy' g' hg'Q hg'P hg'y
  obtain ⟨S, hSR, hSd, hSc⟩ := key t
  refine ⟨S, hSR, hSd, fun g hgQ hgP => ?_⟩
  obtain ⟨y, hyt, hgy⟩ := Set.mem_iUnion₂.1 (hcover hgQ)
  obtain ⟨x, hxS, hx⟩ := hSc y hyt g hgQ hgP hgy
  exact ⟨x, hxS, hx ▸ ⟨g, hgy, rfl⟩⟩

end Sets

section Integral

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Subgroup G} [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

/-- **Integrals of right `K`-invariant functions.** Let `K` be a compact open subgroup of `G`,
`ν` a measure on `H \ G` finite on compact sets, `φ` a function on `H \ G` invariant under right
translation by `K`, and `S` a finite subset of `G` such that the images of the cosets `x K`,
`x ∈ S`, are pairwise disjoint and `φ` vanishes outside their union. Then
`∫ φ dν = ∑_{x ∈ S} φ(H x) ν(image of x K)`. -/
theorem integral_eq_sum_cosetImage {ν : Measure (LeftQuotient H)} [IsFiniteMeasureOnCompacts ν]
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G))
    {φ : LeftQuotient H → ℂ}
    (hφ : ∀ (g : G), ∀ k ∈ K, φ (Quotient.mk _ (g * k)) = φ (Quotient.mk _ g))
    (S : Finset G) (hdisj : (S : Set G).PairwiseDisjoint (cosetImage H K))
    (hsupp : ∀ q, φ q ≠ 0 → ∃ x ∈ S, q ∈ cosetImage H K x) :
    ∫ q, φ q ∂ν = ∑ x ∈ S, φ (Quotient.mk _ x) * (ν.real (cosetImage H K x) : ℂ) := by
  classical
  have hdecomp : φ = fun q => ∑ x ∈ S,
      (cosetImage H K x).indicator (fun _ => φ (Quotient.mk _ x)) q := by
    funext q
    by_cases hq : ∃ x ∈ S, q ∈ cosetImage H K x
    · obtain ⟨x₀, hx₀S, hx₀⟩ := hq
      rw [Finset.sum_eq_single x₀]
      · rw [Set.indicator_of_mem hx₀]
        exact apply_eq_of_mem_cosetImage H hφ hx₀
      · intro y hyS hyx
        have hd := hdisj hyS hx₀S hyx
        rw [Set.indicator_of_notMem]
        intro hy
        exact Set.disjoint_left.1 hd hy hx₀
      · intro h
        exact absurd hx₀S h
    · have h0 : φ q = 0 := by
        by_contra hne
        exact hq (hsupp q hne)
      rw [h0]
      symm
      refine Finset.sum_eq_zero fun x hx => ?_
      rw [Set.indicator_of_notMem]
      intro hqx
      exact hq ⟨x, hx, hqx⟩
  have hmeas : ∀ x, MeasurableSet (cosetImage H K x) := fun x =>
    (isOpen_cosetImage H hKo x).measurableSet
  conv_lhs => rw [hdecomp]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun x _ => ?_
    rw [integral_indicator_const _ (hmeas x), Complex.real_smul, mul_comm]
  · intro x _
    rw [integrable_indicator_iff (hmeas x)]
    exact integrableOn_const (isCompact_cosetImage H hKc x).measure_lt_top.ne

end Integral

section Volume

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G]
  {H : Subgroup G} [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
  {μG : Measure G} {μH : Measure H} [IsMulRightInvariant μH]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]

omit [MeasurableSpace G] [BorelSpace G] [BorelSpace H] [MeasurableMul H] [IsMulRightInvariant μH]
  [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)] in
/-- For a closed subgroup `H` and a measure `μH` on `H` positive on nonempty open sets and finite on
compact sets, `H ∩ x K x⁻¹` has finite positive measure. -/
theorem measureReal_conjugateIntersection_pos [μH.IsOpenPosMeasure] [IsFiniteMeasureOnCompacts μH]
    (hH : IsClosed (H : Set G)) {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (x : G) :
    0 < μH.real (conjugateIntersection H K x) := by
  have hcont : Continuous fun h : H => x⁻¹ * (h : G) * x :=
    (continuous_const.mul continuous_subtype_val).mul continuous_const
  have hopen : IsOpen (conjugateIntersection H K x) := hKo.preimage hcont
  have hne : (conjugateIntersection H K x).Nonempty := ⟨1, by
    show x⁻¹ * ((1 : H) : G) * x ∈ K
    simp only [OneMemClass.coe_one, mul_one, inv_mul_cancel]
    exact K.one_mem⟩
  have hcpt : IsCompact (conjugateIntersection H K x) := by
    have hset : conjugateIntersection H K x =
        ((↑) : H → G) ⁻¹' ((fun g : G => x⁻¹ * g * x) ⁻¹' (K : Set G)) := rfl
    rw [hset]
    refine hH.isClosedEmbedding_subtypeVal.isCompact_preimage ?_
    have himg : (fun g : G => x⁻¹ * g * x) ⁻¹' (K : Set G) =
        (fun k : G => x * k * x⁻¹) '' (K : Set G) := by
      ext g
      simp only [Set.mem_preimage, Set.mem_image, SetLike.mem_coe]
      constructor
      · intro hg
        exact ⟨x⁻¹ * g * x, hg, by group⟩
      · rintro ⟨k, hk, rfl⟩
        convert hk using 1
        group
    rw [himg]
    exact hKc.image ((continuous_const.mul continuous_id).mul continuous_const)
  rw [measureReal_def]
  exact ENNReal.toReal_pos (hopen.measure_ne_zero μH hne) hcpt.measure_lt_top.ne

/-- **Volume of the image of a coset.** For a quotient measure `ν` compatible with `μG` and `μH`,
and `μH(H ∩ x K x⁻¹) ≠ 0`, the image of `x K` in `H \ G` has volume
`μG(x K) / μH(H ∩ x K x⁻¹)`. -/
theorem measureReal_cosetImage_eq_div {ν : Measure (LeftQuotient H)} (hν : IsCompatible H μG μH ν)
    {K : Subgroup G} (hKo : IsOpen (K : Set G)) (hKc : IsCompact (K : Set G)) (x : G)
    (hpos : μH.real (conjugateIntersection H K x) ≠ 0) :
    ν.real (cosetImage H K x) =
      μG.real (cosetSet K x) / μH.real (conjugateIntersection H K x) := by
  rw [← measureReal_conjugateIntersection_mul_cosetImage H μG μH hν hKo hKc x,
    mul_div_cancel_left₀ _ hpos]

omit [TopologicalSpace G] [IsTopologicalGroup G] [BorelSpace G] [MeasurableSpace H] [BorelSpace H]
  [MeasurableMul H] [IsMulRightInvariant μH] [MeasurableSpace (LeftQuotient H)]
  [BorelSpace (LeftQuotient H)] in
/-- For a left-invariant measure the coset `x K` has the volume of `K`. -/
theorem measureReal_cosetSet [MeasurableMul G] [IsMulLeftInvariant μG] (K : Subgroup G) (x : G) :
    μG.real (cosetSet K x) = μG.real (K : Set G) := by
  have hset : cosetSet K x = (fun g : G => x⁻¹ * g) ⁻¹' (K : Set G) := rfl
  rw [hset, measureReal_def, measureReal_def, measure_preimage_mul]

end Volume

section Orbital

open Langlands.TraceFormula

variable {G : Type uG} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

omit [TopologicalSpace G] [IsTopologicalGroup G] in
/-- The weighted orbit function of `f` at `δ` is invariant under right translation by `K` when
the character `ω` is trivial on `K` and `f` is invariant under conjugation by `K`. -/
theorem weightedOrbitFunction_mul_right (ω : G →* Circle) (δ : G)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ) {K : Subgroup G}
    (hωK : ∀ k ∈ K, ω k = 1) (hfK : ∀ k ∈ K, ∀ y : G, f (k⁻¹ * y * k) = f y) (g : G) :
    ∀ k ∈ K, weightedOrbitFunction ω δ hω f (Quotient.mk _ (g * k)) =
      weightedOrbitFunction ω δ hω f (Quotient.mk _ g) := by
  intro k hk
  rw [weightedOrbitFunction_mk, weightedOrbitFunction_mk, map_mul, hωK k hk, mul_one]
  have hconj : (g * k)⁻¹ * δ * (g * k) = k⁻¹ * (g⁻¹ * δ * g) * k := by group
  rw [hconj, hfK k hk]

/-- **Weighted orbital integrals of conjugation-invariant functions as finite sums.** Let `K` be
a compact open subgroup of `G`, `ω` a character trivial on `K` and on the centralizer `C_δ` of
`δ`, and `f` invariant under conjugation by `K`. If `S ⊆ G` is finite, the images of the cosets
`x K` (`x ∈ S`) in `C_δ \ G` are pairwise disjoint, and `f(g⁻¹ δ g) ≠ 0` only for `g` in
`C_δ S K`, then for every measure `ν` on `C_δ \ G` finite on compact sets,
`∫_{C_δ \ G} ω(g) f(g⁻¹ δ g) dν = ∑_{x ∈ S} ω(x) f(x⁻¹ δ x) ν(image of x K)`. -/
theorem weightedOrbitalIntegral_eq_sum {δ : G}
    [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
    [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))] (ω : G →* Circle)
    (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ)
    (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
    [IsFiniteMeasureOnCompacts ν] {K : Subgroup G} (hKo : IsOpen (K : Set G))
    (hKc : IsCompact (K : Set G)) (hωK : ∀ k ∈ K, ω k = 1)
    (hfK : ∀ k ∈ K, ∀ y : G, f (k⁻¹ * y * k) = f y) (S : Finset G)
    (hdisj : (S : Set G).PairwiseDisjoint (cosetImage (twistedCentralizer (MonoidHom.id G) δ) K))
    (hsupp : ∀ g : G, f (g⁻¹ * δ * g) ≠ 0 →
      ∃ x ∈ S, ∃ c ∈ twistedCentralizer (MonoidHom.id G) δ, x⁻¹ * (c * g) ∈ K) :
    weightedOrbitalIntegral ω δ hω ν f =
      ∑ x ∈ S, (ω x : ℂ) * f (x⁻¹ * δ * x) *
        (ν.real (cosetImage (twistedCentralizer (MonoidHom.id G) δ) K x) : ℂ) := by
  unfold weightedOrbitalIntegral
  rw [integral_eq_sum_cosetImage hKo hKc
    (weightedOrbitFunction_mul_right ω δ hω f hωK hfK) S hdisj]
  · rfl
  · intro q hq
    induction q using Quotient.inductionOn with
    | h g =>
      rw [weightedOrbitFunction_mk] at hq
      have hf : f (g⁻¹ * δ * g) ≠ 0 := right_ne_zero_of_mul hq
      obtain ⟨x, hxS, c, hc, hx⟩ := hsupp g hf
      exact ⟨x, hxS, (mem_cosetImage_iff K x g).2 ⟨⟨c, hc⟩, hx⟩⟩

end Orbital

section Summary

open Langlands.TraceFormula

/-- **Integrals over `H \ G` of right `K`-invariant functions as finite sums.** For a topological
group `G`, subgroups `H` and `K`, and `x ∈ G`:

1. if `K` is open, `Q ⊆ G` is compact, and the image in `H \ G` of every `g ∈ Q` with `P g` lies
   in the image of `x K` for some `x ∈ R`, then finitely many `x ∈ R` with pairwise disjoint images
   of `x K` already cover these images;
2. if `K` is compact and open, `ν` is a measure on `H \ G` finite on compact sets, `φ` is
   invariant under right translation by `K` and vanishes outside the pairwise disjoint images of
   the cosets `x K`, `x ∈ S` (`S` finite), then `∫ φ dν = ∑_{x ∈ S} φ(H x) ν(image of x K)`;
3. if `H` is closed with a right-invariant measure `μH` positive on open sets and finite on
   compact sets, `K` is compact and open, and `ν` is compatible with `μG` and `μH`, then
   `μH(H ∩ x K x⁻¹) > 0` and `ν(image of x K) = μG(x K) / μH(H ∩ x K x⁻¹)`;
4. for a left-invariant `μG`, `μG(x K) = μG(K)`;
5. if `K` is compact and open, `ω` is a character trivial on `K` and on the centralizer `C_δ` of
   `δ`, `f` is invariant under conjugation by `K`, `S` is finite with pairwise disjoint images of
   `x K` in `C_δ \ G`, and `f(g⁻¹ δ g) ≠ 0` only for `g ∈ C_δ S K`, then for every measure `ν`
   on `C_δ \ G` finite on compact sets the weighted orbital integral
   `∫_{C_δ \ G} ω(g) f(g⁻¹ δ g) dν` is `∑_{x ∈ S} ω(x) f(x⁻¹ δ x) ν(image of x K)`. -/
def QuotientCosetSumStatement : Prop :=
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H K : Subgroup G),
      IsOpen (K : Set G) → ∀ (Q : Set G), IsCompact Q → ∀ (P : G → Prop) (R : Set G),
      (∀ g ∈ Q, P g → ∃ x ∈ R, (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x) →
      ∃ S : Finset G, (S : Set G) ⊆ R ∧ (S : Set G).PairwiseDisjoint (cosetImage H K) ∧
        ∀ g ∈ Q, P g → ∃ x ∈ S, (Quotient.mk _ g : LeftQuotient H) ∈ cosetImage H K x) ∧
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (H : Subgroup G)
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (ν : Measure (LeftQuotient H)) [IsFiniteMeasureOnCompacts ν] (K : Subgroup G),
      IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ φ : LeftQuotient H → ℂ,
      (∀ (g : G), ∀ k ∈ K, φ (Quotient.mk _ (g * k)) = φ (Quotient.mk _ g)) →
      ∀ S : Finset G, (S : Set G).PairwiseDisjoint (cosetImage H K) →
      (∀ q, φ q ≠ 0 → ∃ x ∈ S, q ∈ cosetImage H K x) →
      ∫ q, φ q ∂ν = ∑ x ∈ S, φ (Quotient.mk _ x) * (ν.real (cosetImage H K x) : ℂ)) ∧
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
      [MeasurableSpace G] [BorelSpace G]
      (H : Subgroup G) [MeasurableSpace H] [BorelSpace H] [MeasurableMul H]
      (μG : Measure G) (μH : Measure H) [IsMulRightInvariant μH] [μH.IsOpenPosMeasure]
      [IsFiniteMeasureOnCompacts μH]
      [MeasurableSpace (LeftQuotient H)] [BorelSpace (LeftQuotient H)]
      (ν : Measure (LeftQuotient H)), IsClosed (H : Set G) → IsCompatible H μG μH ν →
      ∀ K : Subgroup G, IsOpen (K : Set G) → IsCompact (K : Set G) → ∀ x : G,
      0 < μH.real (conjugateIntersection H K x) ∧
        ν.real (cosetImage H K x) =
          μG.real (cosetSet K x) / μH.real (conjugateIntersection H K x)) ∧
  (∀ (G : Type uG) [Group G] [MeasurableSpace G] [MeasurableMul G] (μG : Measure G)
      [IsMulLeftInvariant μG] (K : Subgroup G) (x : G),
      μG.real (cosetSet K x) = μG.real (K : Set G)) ∧
  (∀ (G : Type uG) [Group G] [TopologicalSpace G] [IsTopologicalGroup G] (δ : G)
      [MeasurableSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))]
      [BorelSpace (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ))] (ω : G →* Circle)
      (hω : ∀ c ∈ twistedCentralizer (MonoidHom.id G) δ, ω c = 1) (f : G → ℂ)
      (ν : Measure (LeftQuotient (twistedCentralizer (MonoidHom.id G) δ)))
      [IsFiniteMeasureOnCompacts ν] (K : Subgroup G), IsOpen (K : Set G) →
      IsCompact (K : Set G) → (∀ k ∈ K, ω k = 1) →
      (∀ k ∈ K, ∀ y : G, f (k⁻¹ * y * k) = f y) → ∀ S : Finset G,
      (S : Set G).PairwiseDisjoint (cosetImage (twistedCentralizer (MonoidHom.id G) δ) K) →
      (∀ g : G, f (g⁻¹ * δ * g) ≠ 0 →
        ∃ x ∈ S, ∃ c ∈ twistedCentralizer (MonoidHom.id G) δ, x⁻¹ * (c * g) ∈ K) →
      weightedOrbitalIntegral ω δ hω ν f =
        ∑ x ∈ S, (ω x : ℂ) * f (x⁻¹ * δ * x) *
          (ν.real (cosetImage (twistedCentralizer (MonoidHom.id G) δ) K x) : ℂ))

theorem quotientCosetSum : QuotientCosetSumStatement.{uG} := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro G _ _ _ H K hKo Q hQ P R hR
    exact exists_finset_pairwiseDisjoint_cosetImage H hKo hQ P hR
  · intro G _ _ _ H _ _ ν _ K hKo hKc φ hφ S hdisj hsupp
    exact integral_eq_sum_cosetImage hKo hKc hφ S hdisj hsupp
  · intro G _ _ _ _ _ H _ _ _ μG μH _ _ _ _ _ ν hH hν K hKo hKc x
    have hpos := measureReal_conjugateIntersection_pos (μH := μH) hH hKo hKc x
    exact ⟨hpos, measureReal_cosetImage_eq_div hν hKo hKc x hpos.ne'⟩
  · intro G _ _ _ μG _ K x
    exact measureReal_cosetSet K x
  · intro G _ _ _ δ _ _ ω hω f ν _ K hKo hKc hωK hfK S hdisj hsupp
    exact weightedOrbitalIntegral_eq_sum ω hω f ν hKo hKc hωK hfK S hdisj hsupp

end Summary

end Langlands.QuotientIntegration

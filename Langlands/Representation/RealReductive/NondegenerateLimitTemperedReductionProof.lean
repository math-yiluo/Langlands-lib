import Langlands.Representation.RealReductive.ConnectedNondegenerateLimitTemperedStatement
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.CompactCartanSplitCenter
import Langlands.Representation.RealReductive.CartanSubgroupPolar
import Langlands.Representation.RealReductive.ZeroGroupHaar

/-!
# Reduction of the temperedness of nondegenerate limits to the connected case

This module proves `NondegenerateLimitTemperedReductionStatement`: the connected case
`ConnectedNondegenerateLimitTemperedStatement` implies `NondegenerateLimitTemperedStatement`.
-/

noncomputable section

open MeasureTheory
open scoped InnerProductSpace ENNReal

set_option autoImplicit false

namespace Langlands.RealReductive

universe u v w

namespace NondegenerateLimitTempered

/-- A linear map `M` intertwining a representation `ρ` of `G` on `K'` (through `f`) with a
representation `ρ'` of `G'` maps `K`-finite vectors to `K'`-finite vectors when `f` maps `K'`
into `K`. -/
theorem mem_kFiniteVectors_of_intertwining {G G' : Type*} [Group G] [Group G']
    [TopologicalSpace G] [TopologicalSpace G'] {E E' : Type*} [AddCommGroup E] [Module ℂ E]
    [AddCommGroup E'] [Module ℂ E'] (ρ : Representation ℂ G E) (ρ' : Representation ℂ G' E')
    (f : G' →* G) (K : Subgroup G) (K' : Subgroup G') (hK : ∀ k ∈ K', f k ∈ K)
    (M : E →ₗ[ℂ] E') (hM : ∀ k ∈ K', ∀ x, ρ' k (M x) = M (ρ (f k) x)) {x : E}
    (hx : x ∈ Langlands.Archimedean.kFiniteVectors ρ K) :
    M x ∈ Langlands.Archimedean.kFiniteVectors ρ' K' := by
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hx ⊢
  have hle : Submodule.span ℂ (Set.range fun k : K' => ρ' (k : G') (M x)) ≤
      (Submodule.span ℂ (Set.range fun k : K => ρ (k : G) x)).map M := by
    rw [Submodule.span_le]
    rintro _ ⟨k, rfl⟩
    change ρ' (k : G') (M x) ∈ Submodule.map M _
    rw [hM k k.2]
    exact Submodule.mem_map_of_mem (Submodule.subset_span ⟨⟨f k, hK k k.2⟩, rfl⟩)
  exact Submodule.finiteDimensional_of_le hle

/-- The `K`-finite vectors are stable under `K`. -/
theorem apply_mem_kFiniteVectors {G : Type*} [Group G] [TopologicalSpace G] {E : Type*}
    [AddCommGroup E] [Module ℂ E] (ρ : Representation ℂ G E) (K : Subgroup G) (k₀ : K)
    {x : E} (hx : x ∈ Langlands.Archimedean.kFiniteVectors ρ K) :
    ρ (k₀ : G) x ∈ Langlands.Archimedean.kFiniteVectors ρ K := by
  rw [Langlands.Archimedean.mem_kFiniteVectors_iff] at hx ⊢
  refine Submodule.finiteDimensional_of_le
    (Submodule.span_le.mpr ?_ : _ ≤ Submodule.span ℂ (Set.range fun k : K => ρ (k : G) x))
  rintro _ ⟨k, rfl⟩
  refine Submodule.subset_span ⟨k * k₀, ?_⟩
  simp only [Subgroup.coe_mul, map_mul, Module.End.mul_apply]

/-- The components of an internal direct sum of finitely many submodules: linear maps `P j`
onto `V j` with `∑ j, P j x = x`, commuting with every linear map that preserves each `V i`. -/
theorem exists_components {E : Type*} [AddCommGroup E] [Module ℂ E] {n : ℕ}
    {V : Fin n → Submodule ℂ E} (hint : DirectSum.IsInternal V) :
    ∃ P : Fin n → (E →ₗ[ℂ] E), (∀ j x, P j x ∈ V j) ∧ (∀ x, ∑ j, P j x = x) ∧
      ∀ T : E →ₗ[ℂ] E, (∀ i, ∀ x ∈ V i, T x ∈ V i) → ∀ j x, P j (T x) = T (P j x) := by
  classical
  let e := LinearEquiv.ofBijective (DirectSum.coeLinearMap V) hint
  let P : Fin n → (E →ₗ[ℂ] E) := fun j =>
    (V j).subtype ∘ₗ (DirectSum.component ℂ (Fin n) (fun i => V i) j) ∘ₗ e.symm.toLinearMap
  have hP : ∀ j x, P j x = ((e.symm x) j : E) := fun _ _ => rfl
  have hmem : ∀ j x, P j x ∈ V j := fun j x => by rw [hP]; exact (e.symm x j).2
  have hsum : ∀ x, ∑ j, P j x = x := by
    intro x
    simp only [hP]
    conv_rhs => rw [← e.apply_symm_apply x, ← DirectSum.sum_univ_of (e.symm x)]
    rw [map_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    exact (DirectSum.coeLinearMap_of V j (e.symm x j)).symm
  have hsingle : ∀ i (y : E) (hy : y ∈ V i) j, P j y = if j = i then y else 0 := by
    intro i y hy j
    rw [hP]
    split_ifs with hji
    · subst hji
      rw [hint.ofBijective_coeLinearMap_of_mem hy]
    · rw [hint.ofBijective_coeLinearMap_of_mem_ne (Ne.symm hji) hy]
      rfl
  refine ⟨P, hmem, hsum, fun T hT j x => ?_⟩
  conv_lhs => rw [← hsum x, map_sum, map_sum]
  rw [Finset.sum_eq_single j]
  · rw [hsingle j _ (hT j _ (hmem j x)) j]
    simp
  · intro i _ hij
    rw [hsingle i _ (hT i _ (hmem i x)) j]
    simp [Ne.symm hij]
  · intro h
    exact absurd (Finset.mem_univ j) h

variable {H : Type v} [Group H] [TopologicalSpace H]

/-- For a unitary representation, `⟪a, δ(g) b⟫ = ⟪δ(g⁻¹) a, b⟫`. -/
theorem inner_action_eq_inner_action_inv (δ : HilbertRepresentation.{v, w} H)
    (hU : δ.IsUnitary) (g : H) (a b : δ.Space) :
    ⟪a, δ.action g b⟫_ℂ = ⟪δ.action g⁻¹ a, b⟫_ℂ := by
  have h1 : δ.action g (δ.action g⁻¹ a) = a := by
    rw [← mul_apply_eq_comp, ← map_mul, mul_inv_cancel, map_one, one_apply_eq_self]
  conv_lhs => rw [← h1]
  exact hU g _ _

/-- For a unitary representation, the orthogonal projection onto a closed subspace invariant
under a subgroup `S` commutes with the operators of `S`. -/
theorem starProjection_action (δ : HilbertRepresentation.{v, w} H) (hU : δ.IsUnitary)
    (S : Subgroup H) (V : Submodule ℂ δ.Space) [V.HasOrthogonalProjection]
    (hinv : ∀ g ∈ S, ∀ v ∈ V, δ.action g v ∈ V) {g : H} (hg : g ∈ S) (x : δ.Space) :
    V.starProjection (δ.action g x) = δ.action g (V.starProjection x) := by
  refine Submodule.eq_starProjection_of_mem_of_inner_eq_zero
    (hinv g hg _ (V.starProjection_apply_mem x)) fun y hy => ?_
  rw [← map_sub, ← inner_conj_symm, inner_action_eq_inner_action_inv δ hU, inner_conj_symm]
  exact Submodule.starProjection_inner_eq_zero x _ (hinv g⁻¹ (S.inv_mem hg) y hy)

/-- A measurable function in `L^p` of finitely many measures is in `L^p` of their sum. -/
theorem memLp_finset_sum_measure {α ι : Type*} [MeasurableSpace α] {f : α → ℂ} {p : ℝ≥0∞}
    (s : Finset ι) (μ : ι → Measure α) (h : ∀ i ∈ s, MemLp f p (μ i)) :
    MemLp f p (∑ i ∈ s, μ i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha]
    exact (h a (Finset.mem_insert_self a s)).add_measure
      (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

end NondegenerateLimitTempered

open NondegenerateLimitTempered in
/-- **Reduction to the connected case.** `ConnectedNondegenerateLimitTemperedStatement`
implies `NondegenerateLimitTemperedStatement`. -/
theorem nondegenerateLimitTemperedReduction :
    NondegenerateLimitTemperedReductionStatement.{u, v, w} := by
  intro hconn 𝔸 _ _ _ _ _ H _ _ _ R _ _ μ _ δ hlim hU
  classical
  obtain ⟨-, n, V, hint, hV⟩ := hlim
  unfold RealReductiveGroup.IsNondegenerateLimitSubspace at hV
  choose hVc hinv 𝔥 lam Δ hlimj hndj using hV
  let H0 := Subgroup.connectedComponentOfOne H
  let S := R.identityComponent
  have hcc := compactCartanIdentityComponent R
  obtain ⟨-, hreps, hfin, hCC, hKS⟩ := hcc
  have : ConnectedSpace H0 := Subtype.connectedSpace (isConnected_connectedComponent (x := (1 : H)))
  let δj : Fin n → HilbertRepresentation.{v, w} H0 := fun j =>
    δ.subrepresentation H0 (V j) (hVc j) (hinv j)
  have hUj : ∀ j, (δj j).IsUnitary := by
    intro j g x y
    change ⟪δ.action (g : H) (x : V j).val, δ.action (g : H) (y : V j).val⟫_ℂ =
      ⟪(x : V j).val, (y : V j).val⟫_ℂ
    exact hU (g : H) (x : V j).val (y : V j).val
  refine ⟨fun g x y => hU (g : H) x y, fun p hp v hv w hw => ?_⟩
  obtain ⟨P, hPmem, hPsum, hPcomm⟩ := exists_components hint
  rcases isEmpty_or_nonempty (Fin n) with hn | ⟨⟨j₀⟩⟩
  · have hw0 : w = 0 := by
      rw [← hPsum w, Finset.univ_eq_empty, Finset.sum_empty]
    simp only [hw0, map_zero, inner_zero_right]
    exact MemLp.zero'
  -- the compact Cartan subalgebra of one constituent
  have h𝔥 : S.IsCompactCartan (𝔥 j₀) := (hlimj j₀).1
  obtain ⟨𝔱, h𝔱⟩ := hCC.mp ⟨𝔥 j₀, h𝔥⟩
  have hH0Z : H0 ≤ R.zeroGroup := R.connectedComponentOfOne_le_zeroGroup_of_lieSplitComponent_eq_bot
    (R.lieSplitComponent_eq_bot_of_isCompactCartan h𝔱)
  have hSZ : S.zeroGroup = ⊤ := S.zeroGroup_eq_top_of_isCompactCartan h𝔥
  -- the inclusion of the identity component into `⁰H`
  let : MeasurableSpace S.zeroGroup := borel _
  have : BorelSpace S.zeroGroup := ⟨rfl⟩
  let ι : S.zeroGroup →* R.zeroGroup :=
    { toFun := fun x => ⟨((x : H0) : H), hH0Z (x : H0).2⟩
      map_one' := rfl
      map_mul' := fun _ _ => rfl }
  have hrange : ∀ z : R.zeroGroup, z ∈ Set.range ι ↔ (z : H) ∈ H0 := by
    intro z
    constructor
    · rintro ⟨x, rfl⟩
      exact (x : H0).2
    · intro hz
      exact ⟨⟨⟨z, hz⟩, by rw [hSZ]; trivial⟩, rfl⟩
  have hH0open : IsOpen ((H0 : Set H)) := R.isOpen_connectedComponentOfOne
  have hrange_open : IsOpen (Set.range ι) := by
    have : Set.range ι = (Subtype.val : R.zeroGroup → H) ⁻¹' (H0 : Set H) := by
      ext z
      exact hrange z
    rw [this]
    exact hH0open.preimage continuous_subtype_val
  have hι : Topology.IsOpenEmbedding ι := by
    refine ⟨?_, hrange_open⟩
    have hcomp : ((Subtype.val : R.zeroGroup → H) ∘ ι) =
        (Subtype.val : H0 → H) ∘ (Subtype.val : S.zeroGroup → H0) := rfl
    refine (Topology.IsEmbedding.subtypeVal.of_comp_iff).mp ?_
    rw [hcomp]
    exact Topology.IsEmbedding.subtypeVal.comp Topology.IsEmbedding.subtypeVal
  let := R.secondCountableTopology_zeroGroup
  let ν : Measure S.zeroGroup := μ.comap ι
  have hν : ν.IsHaarMeasure := Measure.IsHaarMeasure.comap (mH := inferInstance) μ hι
  have hιm : MeasurableEmbedding ι := hι.measurableEmbedding
  have hmap : ν.map ι = μ.restrict (Set.range ι) := hιm.map_comap μ
  -- the constituents are tempered
  have htemp : ∀ j, IsTempered S (δj j) ν := fun j =>
    hconn 𝔸 H0 S ν (𝔥 j) (lam j) (Δ j) (δj j) (hlimj j) (hndj j) (hUj j)
  -- `K`-finite vectors of the constituents
  have hKK : ∀ k ∈ S.maximalCompact, H0.subtype k ∈ R.maximalCompact := by
    intro k hk
    rw [hKS] at hk
    exact hk
  have hOP : ∀ j, (V j).HasOrthogonalProjection := fun j => by
    have := (hVc j).completeSpace_coe
    infer_instance
  let Q : ∀ j, δ.Space →ₗ[ℂ] (δj j).Space := fun j => ((V j).orthogonalProjectionOnto :
    δ.Space →ₗ[ℂ] V j)
  let P' : ∀ j, δ.Space →ₗ[ℂ] (δj j).Space := fun j => (P j).codRestrict (V j) (hPmem j)
  have hQfin : ∀ j, ∀ x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation δ.action) R.maximalCompact,
      Q j x ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation (δj j).action) S.maximalCompact := by
    intro j x hx
    refine mem_kFiniteVectors_of_intertwining _ _ H0.subtype _ _ hKK (Q j) ?_ hx
    intro k _ y
    apply Subtype.ext
    exact (starProjection_action δ hU H0 (V j) (hinv j) k.2 y).symm
  have hPfin : ∀ j, ∀ x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation δ.action) R.maximalCompact,
      P' j x ∈ Langlands.Archimedean.kFiniteVectors
        (Langlands.Archimedean.linearRepresentation (δj j).action) S.maximalCompact := by
    intro j x hx
    refine mem_kFiniteVectors_of_intertwining _ _ H0.subtype _ _ hKK (P' j) ?_ hx
    intro k _ y
    apply Subtype.ext
    exact (hPcomm (δ.action (k : H) : δ.Space →ₗ[ℂ] δ.Space)
      (fun i z hz => hinv i (k : H) k.2 z hz) j y).symm
  -- coefficients on the identity component
  have hcoeff : ∀ (g : H0) (x : δ.Space), ⟪x, δ.action (g : H) w⟫_ℂ =
      ∑ j, ⟪Q j x, (δj j).action g (P' j w)⟫_ℂ := by
    intro g x
    conv_lhs => rw [← hPsum w]
    rw [map_sum, inner_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    change _ = ⟪(V j).orthogonalProjectionOnto x,
      (⟨δ.action (g : H) (P j w), hinv j (g : H) g.2 _ (hPmem j w)⟩ : V j)⟫_ℂ
    rw [Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right]
  have hH0 : ∀ x ∈ Langlands.Archimedean.kFiniteVectors
      (Langlands.Archimedean.linearRepresentation δ.action) R.maximalCompact,
      MemLp (fun z : R.zeroGroup => ⟪x, δ.action (z : H) w⟫_ℂ) (ENNReal.ofReal p)
        (μ.restrict (Set.range ι)) := by
    intro x hx
    rw [← hmap, hιm.memLp_map_measure_iff]
    have : (fun z : R.zeroGroup => ⟪x, δ.action (z : H) w⟫_ℂ) ∘ ι =
        fun g : S.zeroGroup => ∑ j, ⟪Q j x, (δj j).action (g : H0) (P' j w)⟫_ℂ := by
      funext g
      exact hcoeff (g : H0) x
    rw [this]
    exact memLp_finsetSum _ fun j _ =>
      (htemp j).2 p hp (Q j x) (hQfin j x hx) (P' j w) (hPfin j w hw)
  -- translation to the other cosets
  have : Fintype (H ⧸ H0) := Fintype.ofFinite _
  choose kq hkq using hreps
  let kz : H ⧸ H0 → R.zeroGroup := fun q => ⟨kq q, R.maximalCompact_le_zeroGroup (kq q).2⟩
  let s : H ⧸ H0 → Set R.zeroGroup := fun q => (fun z => (kz q)⁻¹ * z) ⁻¹' Set.range ι
  have hs_meas : ∀ q, MeasurableSet (s q) := fun q =>
    (hrange_open.preimage (continuous_const.mul continuous_id)).measurableSet
  have hcover : (⋃ q, s q) = Set.univ := by
    refine Set.eq_univ_of_forall fun z => Set.mem_iUnion.mpr ⟨((z : H) : H ⧸ H0), ?_⟩
    change (kz _)⁻¹ * z ∈ Set.range ι
    rw [hrange]
    exact QuotientGroup.eq.mp (hkq _)
  have hcoset : ∀ q, MemLp (fun z : R.zeroGroup => ⟪v, δ.action (z : H) w⟫_ℂ)
      (ENNReal.ofReal p) (μ.restrict (s q)) := by
    intro q
    have hpre : (fun y => kz q * y) ⁻¹' s q = Set.range ι := by
      ext y
      simp [s]
    have hμ : μ.restrict (s q) = (μ.restrict (Set.range ι)).map (fun y => kz q * y) := by
      rw [← hpre, ← Measure.restrict_map (measurable_const_mul _) (hs_meas q),
        map_mul_left_eq_self]
    have he : MeasurableEmbedding (fun y : R.zeroGroup => kz q * y) :=
      (MeasurableEquiv.mulLeft (kz q)).measurableEmbedding
    rw [hμ, he.memLp_map_measure_iff]
    have hv' := apply_mem_kFiniteVectors
      (Langlands.Archimedean.linearRepresentation δ.action) R.maximalCompact (kq q)⁻¹ hv
    convert hH0 _ hv' using 1
    funext y
    simp only [Function.comp_apply, Subgroup.coe_mul, map_mul, mul_apply_eq_comp]
    rw [inner_action_eq_inner_action_inv δ hU]
    rfl
  have hle : μ ≤ Measure.sum fun q => μ.restrict (s q) := by
    calc μ = μ.restrict (⋃ q, s q) := by rw [hcover, Measure.restrict_univ]
      _ ≤ _ := Measure.restrict_iUnion_le
  rw [Measure.sum_fintype] at hle
  exact (memLp_finset_sum_measure _ _ fun q _ => hcoset q).mono_measure hle

end Langlands.RealReductive

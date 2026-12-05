import Langlands.Covering.KazhdanPatterson.KPSupportMatrixCut
import Langlands.Covering.KazhdanPatterson.KPJacquetInductionSupportCriterionStatement
import Langlands.Covering.KazhdanPatterson.MetaplecticTensorProductComparison
import Langlands.Representation.CuspidalSupport.MinimalWeylTransportProof

/-! # Support matrices from two conjugate quasicuspidal data

Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a metaplectic tensor product of irreducible genuine representations
on the covered Levi of a block shape `B`, embedded in the induction of an irreducible
quasicuspidal representation `X₁` of the covered Levi of a refinement `B.flatten S₁`. Let `X₂` be
a conjugate of `X₁` by lifts of two permutations `u` and `v` carrying the blocks of
`B.flatten S₁` onto those of a second refinement `B.flatten S₂`, where `v` preserves the blocks
of `B` and `u` is increasing on each block of `B`. Then the flow matrix of the classes of the
factors of `X₁` under `u` is a support matrix of the family `π`. If it is diagonal, `u`
preserves the blocks of `B`. -/

noncomputable section

namespace Langlands.KazhdanPatterson

open CategoryTheory
open GeneralLinear (BlockShape)
open Geometric (blockIndex)
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

section Family

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ} (hn : (n : F) ≠ 0)
  (K : ∀ s : ℕ, CentralTwoCocycle (GeneralLinear s F) (rootsOfUnity n F))
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (D : ∀ s, LocalSplitData (projection ((K s).pointwiseMul (determinantTwist H c))))
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))

/-- The cover `(K s).pointwiseMul (determinantTwist H c)` of `GL_s(F)`. -/
local notation "𝒢" s:max => CentralTwoCocycle.pointwiseMul (K s) (determinantTwist H c)

set_option maxHeartbeats 8000000 in
/-- **A support matrix from two conjugate quasicuspidal data.** Let `τ = (π₁ ⊗ ⋯ ⊗ πₖ)_ω` be a
metaplectic tensor product of irreducible genuine representations on the covered Levi of `B`
with a nonzero map `ι` to the relative induction of an irreducible quasicuspidal genuine
representation `X₁` of the covered Levi of `B.flatten S₁`. Let `X₂` be an irreducible genuine
representation of the covered Levi of `B.flatten S₂` isomorphic to the conjugates of `X₁` by a
lift `g` of a permutation `u` and by a lift `x` of a permutation `v`, both carrying the blocks of
`B.flatten S₁` onto those of `B.flatten S₂`. Assume that `u` is increasing on every block of `B`,
that `v` preserves the blocks of `B`, and that map data with cochain `1` exist for all block
shapes. Then the flow matrix under `u` of the classes of the factors of `X₁` is a support matrix
of `π`, and if it is diagonal then `u` preserves the blocks of `B`. -/
theorem exists_isKPSupportMatrix_of_conjugateData
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hmd : ∀ (s : ℕ) (C : BlockShape s), 0 < s → ∃ m : NormalizedTwoCocycle.MapData
      (blockLeviCocycle C (fun k => K (C.size k)) H c) (𝒢 s) (MonoidHom.id _)
      (C.leviEmbedding F), ∀ g, m.cochain g = 1)
    {r : ℕ} (B : BlockShape r) (hB : 0 < B.length)
    (π : ∀ i : Fin B.length,
      KPGenuineSmoothRep.{u, u} (𝒢 (B.size i)) (D (B.size i)).topology ε)
    (hπ : ∀ i, letI := (D (B.size i)).topology; (π i).obj.IsIrreducible)
    (m : NormalizedTwoCocycle.MapData (blockLeviCocycle B (fun i => K (B.size i)) H c)
      (𝒢 r) (MonoidHom.id (rootsOfUnity n F)) (B.leviEmbedding F))
    (ω : Subgroup.center (𝒢 r).Extension →* ℂˣ)
    (τ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε B)
    (hτ : IsGenuineMetaplecticTensorProduct B n (𝒢 r) hn (D r) ε (fun i => K (B.size i)) H c m
      hA (fun i => D (B.size i)) hB π ω τ)
    (S₁ S₂ : Geometric.BlockRefinement B)
    (X₁ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S₁))
    (X₂ : KPGenuineLeviSmoothRep.{u, u} (𝒢 r) (D r).topology ε (B.flatten S₂))
    (hX₁ : letI := (D r).topology; X₁.obj.IsIrreducible)
    (hX₁c : letI := (D r).topology
      IsKPLeviQuasicuspidal (𝒢 r) (D r) hn (B.flatten S₁) X₁.obj.representation)
    (hX₂ : letI := (D r).topology; X₂.obj.IsIrreducible)
    (ι : letI := (D r).topology
      τ.obj ⟶ (refinedCoveredInductionFunctor.{u, u} B S₁ (𝒢 r) (D r) hn).obj X₁.obj)
    (hι : ι ≠ 0)
    {u : Equiv.Perm (Fin r)}
    (hu : CuspidalSupport.ConjugatesLevi (F := F) (B.flatten S₁) (B.flatten S₂) u)
    (hu_inc : ∀ i, StrictMono (fun a : Fin (B.size i) => u (B.index i a)))
    (g : (𝒢 r).Extension) (hgP : projection (𝒢 r) g = GeneralLinear.permutation r F u)
    (hg : ∀ y : (𝒢 r).Extension, y ∈ leviPreimage (B.flatten S₂) (𝒢 r) ↔
      g⁻¹ * y * g ∈ leviPreimage (B.flatten S₁) (𝒢 r))
    (eg : letI := (D r).topology
      (Aubert.General.conjugationFunctor g hg).obj X₁.obj ≅ X₂.obj)
    {v : Equiv.Perm (Fin r)}
    (hv : CuspidalSupport.ConjugatesLevi (F := F) (B.flatten S₁) (B.flatten S₂) v)
    (hvB : v ∈ Geometric.blockWeyl B)
    (x : (𝒢 r).Extension) (hxP : projection (𝒢 r) x = GeneralLinear.permutation r F v)
    (hx : ∀ y : (𝒢 r).Extension, y ∈ leviPreimage (B.flatten S₂) (𝒢 r) ↔
      x⁻¹ * y * x ∈ leviPreimage (B.flatten S₁) (𝒢 r))
    (ex : letI := (D r).topology
      (Aubert.General.conjugationFunctor x hx).obj X₁.obj ≅ X₂.obj) :
    ∃ P : Fin B.length → Fin B.length → Multiset (KPWeakClass hn K H c D ε),
      IsKPSupportMatrix hn hA K H c D ε B π P ∧
        ((∀ i j, i ≠ j → P i j = 0) → u ∈ Geometric.blockWeyl B) := by
  classical
  let : TopologicalSpace (𝒢 r).Extension := (D r).topology
  have : NeZero n := ⟨fun h0 => hn (by rw [h0, Nat.cast_zero])⟩
  have hr : 0 < r := by
    have h1 := Finset.single_le_sum (f := B.size) (fun i _ => Nat.zero_le (B.size i))
      (Finset.mem_univ ⟨0, hB⟩)
    rw [B.sum_eq] at h1
    exact lt_of_lt_of_le (B.positive ⟨0, hB⟩) h1
  have hS₁ : ∀ i, 0 < (S₁ i).length := fun i =>
    CuspidalSupport.length_pos_of_pos (S₁ i) (B.positive i)
  have hC₁ : 0 < (B.flatten S₁).length := CuspidalSupport.length_pos_of_pos _ hr
  have hC₂ : 0 < (B.flatten S₂).length := CuspidalSupport.length_pos_of_pos _ hr
  -- Map data with cochain one.
  obtain ⟨m₁, hm₁⟩ := hmd r B hr
  choose mᵢ hmᵢ using fun i => hmd _ (S₁ i) (B.positive i)
  obtain ⟨m₀, hm₀⟩ := hmd r (B.flatten S₁) hr
  obtain ⟨m₀', -⟩ := hmd r (B.flatten S₂) hr
  have hτ₁ := (isGenuineMetaplecticTensorProduct_iff_of_comparison B n (𝒢 r) hn (D r) ε
    (fun i => K (B.size i)) H c m m₁ hA (fun i => D (B.size i)) hB π ω τ).mp hτ
  -- The factors of the first datum and the embeddings of the `πᵢ`.
  obtain ⟨α, hα, ω₀, hX₁α, hdata⟩ :=
    exists_kpNormalizedInduction_factorData_of_refinedCoveredInduction B S₁ K hn H c ε D m₁ hB
      π τ mᵢ m₀ hS₁ hC₁ hm₁ hmᵢ hm₀ ω hτ₁ hπ
      (fun i => kpNormalizedJacquet_hasFiniteLength_of_isIrreducible _ (D _) hn ε (S₁ i) (π i)
        (hπ i))
      (fun i => leviPreimage_isAdmissible_of_isIrreducible _ (D _) hn (S₁ i))
      X₁ hX₁ (leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn _ X₁.obj hX₁) hX₁c ι hι
  -- The factors of the second datum.
  obtain ⟨β, ω₂, hβ, hX₂β⟩ := exists_isGenuineMetaplecticTensorProduct_of_isAdmissible
    (B.flatten S₂) n (𝒢 r) hn (D r) ε (fun k => K ((B.flatten S₂).size k)) H c m₀' hA
    (fun k => D ((B.flatten S₂).size k)) hC₂ X₂ hX₂
    (leviPreimage_isAdmissible_of_isIrreducible (𝒢 r) (D r) hn _ X₂.obj hX₂)
  have hclsu := fun k => kpWeakClassOf_eq_of_conjugate hn K H c D ε hA (B.flatten S₁)
    (B.flatten S₂) m₀ m₀' hC₁ hC₂ hu g hgP hg α β hα hβ ω₀ ω₂ X₁ X₂ hX₁α hX₂β eg k
  have hclsv := fun k => kpWeakClassOf_eq_of_conjugate hn K H c D ε hA (B.flatten S₁)
    (B.flatten S₂) m₀ m₀' hC₁ hC₂ hv x hxP hx α β hα hβ ω₀ ω₂ X₁ X₂ hX₁α hX₂β ex k
  let cls : Fin (B.flatten S₁).length → KPWeakClass hn K H c D ε :=
    fun k => kpWeakClassOf hn K H c D ε (α k) (hα k)
  let cls₂ : Fin (B.flatten S₂).length → KPWeakClass hn K H c D ε :=
    fun l => kpWeakClassOf hn K H c D ε (β l) (hβ l)
  have hblk : ∀ a b, blockIndex (B.flatten S₁) a = blockIndex (B.flatten S₁) b →
      blockIndex B (u a) = blockIndex B (u b) := by
    intro a b hab
    rw [blockIndex_eq_flattenCoarseLabel B S₂ (u a), blockIndex_eq_flattenCoarseLabel B S₂ (u b),
      CuspidalSupport.blockIndex_apply_eq_blockMap hu a,
      CuspidalSupport.blockIndex_apply_eq_blockMap hu b, hab]
  -- Rows.
  have hnested : ∀ (i : Fin B.length) (j : Fin (S₁ i).length),
      kpWeakClassOf hn K H c D ε (nestedRankRep B S₁ K H c ε D α i j)
        (isIrreducible_nestedRankRep B S₁ K H c ε D α hα i j) =
      cls (B.flattenBlockEquiv S₁ ⟨i, j⟩) := fun i j =>
    kpWeakClassOf_eq_of_heq hn K H c D ε (B.flatten_size_flattenBlockEquiv S₁ ⟨i, j⟩).symm
      (nestedRankRep_heq B S₁ K H c ε D α i j) _ _
  have hrow : ∀ i, IsKPWeakCuspidalSupport hn hA K H c D ε (π i)
      (∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S₁ k = i), {cls k}) := by
    intro i
    obtain ⟨ωᵢ, Zᵢ, hZ, hZc, hsub⟩ := hdata i
    refine ⟨S₁ i, hS₁ i, mᵢ i, ωᵢ, nestedRankRep B S₁ K H c ε D α i,
      isIrreducible_nestedRankRep B S₁ K H c ε D α hα i, Zᵢ, hZ, hZc, hsub, ?_⟩
    rw [sum_filter_flattenCoarseLabel_eq_map]
    exact Multiset.map_congr rfl fun j _ => (hnested i j).symm
  -- Columns.
  have hcol_eq : ∀ j : Fin B.length,
      ∑ k ∈ Finset.univ.filter (fun k => flattenTargetLabel B S₁ u k = j), ({cls k} : Multiset _) =
        ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S₁ k = j), {cls k} := by
    intro j
    have h1 := sum_filter_singleton_equiv (CuspidalSupport.blockEquiv hu)
      (flattenTargetLabel B S₁ u) (flattenCoarseLabel B S₂)
      (fun k => (flattenTargetLabel_eq_blockMap B S₁ S₂ u k).symm) cls cls₂
      (fun k => (hclsu k).symm) (fun y => y = j)
    have h2 := sum_filter_singleton_equiv (CuspidalSupport.blockEquiv hv)
      (flattenCoarseLabel B S₁) (flattenCoarseLabel B S₂)
      (fun k => flattenCoarseLabel_blockMap_of_mem_blockWeyl B S₁ S₂ hvB k) cls cls₂
      (fun k => (hclsv k).symm) (fun y => y = j)
    exact h1.trans h2.symm
  -- Partial row sums.
  have hpart : ∀ (i : Fin B.length) (p : Fin B.length → Prop) [DecidablePred p],
      ∑ j ∈ Finset.univ.filter p, blockFlowMatrix B S₁ u cls i j =
        ∑ k' ∈ Finset.univ.filter
          (fun k' : Fin (S₁ i).length => p (flattenTargetLabel B S₁ u (B.flattenBlockEquiv S₁ ⟨i, k'⟩))),
          {cls (B.flattenBlockEquiv S₁ ⟨i, k'⟩)} := by
    intro i p _
    rw [sum_blockFlowMatrix_row_filter]
    exact sum_filter_flattenCoarseLabel B S₁ i (fun k => p (flattenTargetLabel B S₁ u k))
      (fun k => ({cls k} : Multiset _))
  refine ⟨blockFlowMatrix B S₁ u cls, ⟨fun j => ?_, fun i => ?_, ?_⟩,
    fun hdiag => mem_blockWeyl_of_blockFlowMatrix_diagonal B S₁ u cls hblk hdiag⟩
  · rw [sum_blockFlowMatrix_column, hcol_eq]
    exact hrow j
  · rw [sum_blockFlowMatrix_row]
    exact hrow i
  · intro i j₀ b t hb ht h hhead _
    obtain ⟨ωᵢ, Zᵢ, hZ, hZc, hsub⟩ := hdata i
    have hsize : ∑ k ∈ Finset.univ.filter (fun k => flattenCoarseLabel B S₁ k = i ∧
        flattenTargetLabel B S₁ u k ≤ j₀), (B.flatten S₁).size k = b := by
      rw [sum_blockFlowMatrix_row_filter] at hhead
      exact (sum_map_sum_singleton _ cls (fun w : KPWeakClass hn K H c D ε => w.1)).symm.trans hhead
    have hle : ∀ y : Fin (B.size i), blockIndex B (u (B.index i y)) ≤ j₀ ↔ (y : ℕ) < b := by
      intro y
      rw [← hsize]
      exact blockIndex_apply_index_le_iff B S₁ u i (hu_inc i) hblk j₀ y
    have hcut : ∀ y z : Fin (B.size i), blockIndex (S₁ i) y = blockIndex (S₁ i) z →
        ((y : ℕ) < b ↔ (z : ℕ) < b) := by
      intro y z hyz
      rw [← hle y, ← hle z, hblk _ _
        ((ProductLeviMinimalIndex.blockIndex_flatten_index_eq_iff B S₁ i y z).mpr hyz)]
    have htarget : ∀ k' : Fin (S₁ i).length,
        flattenTargetLabel B S₁ u (B.flattenBlockEquiv S₁ ⟨i, k'⟩) ≤ j₀ ↔
          (((S₁ i).index k' ⟨0, (S₁ i).positive k'⟩ : Fin (B.size i)) : ℕ) < b := by
      intro k'
      rw [flattenTargetLabel_flattenBlockEquiv B S₁ u i hblk]
      exact hle _
    obtain ⟨σ, σ₁, σ₂, m₂, ω₂', h1, h2, h3, h4, h5, h6⟩ :=
      exists_cut_subquotient_of_kpNormalizedInduction hn K H c D ε hA hmd (S₁ i) (hS₁ i) (mᵢ i)
        ωᵢ (nestedRankRep B S₁ K H c ε D α i) (isIrreducible_nestedRankRep B S₁ K H c ε D α hα i)
        Zᵢ hZ hZc (π i) (hπ i) hsub b t hb ht h hcut
    refine ⟨σ, σ₁, σ₂, m₂, ω₂', h1, h2, h3, h4, ?_, ?_⟩
    · have heq : ∑ j ∈ Finset.univ.filter (· ≤ j₀), blockFlowMatrix B S₁ u cls i j =
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin (S₁ i).length =>
            (((S₁ i).index k' ⟨0, (S₁ i).positive k'⟩ : Fin (B.size i)) : ℕ) < b),
            {kpWeakClassOf hn K H c D ε (nestedRankRep B S₁ K H c ε D α i k')
              (isIrreducible_nestedRankRep B S₁ K H c ε D α hα i k')} := by
        rw [hpart i (· ≤ j₀)]
        refine Finset.sum_congr (Finset.filter_congr fun k' _ => htarget k') fun k' _ => ?_
        rw [hnested]
      rw [heq]
      exact h5
    · have heq : ∑ j ∈ Finset.univ.filter (j₀ < ·), blockFlowMatrix B S₁ u cls i j =
          ∑ k' ∈ Finset.univ.filter (fun k' : Fin (S₁ i).length =>
            b ≤ (((S₁ i).index k' ⟨0, (S₁ i).positive k'⟩ : Fin (B.size i)) : ℕ)),
            {kpWeakClassOf hn K H c D ε (nestedRankRep B S₁ K H c ε D α i k')
              (isIrreducible_nestedRankRep B S₁ K H c ε D α hα i k')} := by
        rw [hpart i (j₀ < ·)]
        refine Finset.sum_congr (Finset.filter_congr fun k' _ => ?_) fun k' _ => ?_
        · rw [← not_le, htarget k', not_lt]
        · rw [hnested]
      rw [heq]
      exact h6

end Family

end Langlands.KazhdanPatterson

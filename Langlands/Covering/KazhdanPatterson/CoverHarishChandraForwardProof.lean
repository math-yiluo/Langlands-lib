import Langlands.Covering.KazhdanPatterson.CoveredLeviDeterminantUnitStructure
import Langlands.Representation.CuspidalSupport.DeterminantUnitCartanSupport
import Langlands.AllField.Representation.CuspidalSupport.DeterminantUnitCartanSupport
import Langlands.Representation.CuspidalSupport.DualAveraging
import Langlands.Representation.CuspidalSupport.HarishChandraBoundaryProof
import Langlands.Group.GL.CartanProof
import Langlands.Representation.Geometric.BlockWeylCutProof
import Langlands.Representation.Geometric.WeylMinimalRepresentativeProof
import Langlands.Topology.Nonarchimedean.Subgroup

/-!
# Harish-Chandra's compactness theorem on covered standard Levis of `GL_r`

A cuspidal smooth representation of a covered standard Levi `M̃_K` of a cover of `GL_r(F)` has
compactly supported smooth-dual matrix coefficients on the subgroup `H̃_K` of elements whose
block determinants have absolute value one. The proof is the contraction argument of
Bernstein–Zelevinsky (1976, 3.21): an averaged translate `e_H τ(c t) w` by a lift `t` of a
dominant block torus element with one deep gap vanishes, because `w` is a sum of `Ũ`-relations
for the lifted unipotent radical of the corresponding maximal parabolic and `t` contracts that
radical; the remaining torus elements of `H̃_K` form a finite set modulo compact subgroups.
-/

noncomputable section

open Filter Topology

namespace Langlands.KazhdanPatterson

open NormalizedTwoCocycle.Extension (projection projection_surjective)
open GeneralLinear (BlockShape)
open Geometric (blockIndex)
open CuspidalSupport.LeviAdmissibility (SplitUnipotent leviTorus integralLevi isCompact_integralLevi
  mem_integralLevi)

attribute [local instance] trivialCoefficientAction

universe u v

section Entries

variable {F : Type u} [Field F] {r : ℕ}

/-- Consecutive coordinates of one block have consecutive standard numbers. -/
theorem index_val_succ (B : BlockShape r) (i : Fin B.length) (a : ℕ) (ha : a + 1 < B.size i) :
    (B.index i ⟨a + 1, ha⟩).val = (B.index i ⟨a, by omega⟩).val + 1 := by
  rw [CuspidalSupport.LeviAdmissibility.index_val, CuspidalSupport.LeviAdmissibility.index_val]
  simp only
  omega

/-- The edge between the coordinates `a` and `a + 1` of block `i` of the standard Levi with
simple roots `K` is a simple root in `K`. -/
theorem mem_of_val_eq_index {K : Finset (Fin (r - 1))} (i : Fin (kpRootShape r K).length)
    (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i) (β : Fin (r - 1))
    (hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val) : β ∈ K := by
  by_contra hβK
  have hcut : β ∈ (kpRootShape r K).cuts := by
    rw [kpRootShape_cuts]
    exact Finset.mem_compl.mpr hβK
  have h := (Geometric.blockIndex_eq_iff_cut_sides (kpRootShape r K)
    ((kpRootShape r K).index i ⟨a, by omega⟩) ((kpRootShape r K).index i ⟨a + 1, ha⟩)).mp
    (by rw [Geometric.blockIndex_index, Geometric.blockIndex_index]) β hcut
  rw [index_val_succ] at h
  omega

/-- Let `β` be the simple root between the coordinates `a` and `a + 1` of block `i` of the
standard Levi `M_K`. The blocks of an element `m` of `M_K` whose block-diagonal matrix lies in
the unipotent radical `U_{K∖{β}}` agree with the identity outside the upper right corner of
block `i` split after its first `a + 1` coordinates. -/
theorem leviEmbedding_entry_eq_of_mem_unipotent_erase {K : Finset (Fin (r - 1))}
    (i : Fin (kpRootShape r K).length) (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i)
    (β : Fin (r - 1)) (hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val)
    (m : (kpRootShape r K).Levi F)
    (hm : (kpRootShape r K).leviEmbedding F m ∈
      (kpRootShape r (K.erase β)).unipotentSubgroup F)
    (j : Fin (kpRootShape r K).length) (b b' : Fin ((kpRootShape r K).size j))
    (hc : ¬ (j = i ∧ b.val ≤ a ∧ a < b'.val)) :
    (m j : Matrix (Fin ((kpRootShape r K).size j)) (Fin ((kpRootShape r K).size j)) F) b b' =
      (1 : Matrix (Fin ((kpRootShape r K).size j)) (Fin ((kpRootShape r K).size j)) F) b b' := by
  classical
  rw [← (kpRootShape r K).leviEmbedding_apply_same F m j b b']
  obtain ⟨hpar, hdiag⟩ := (Geometric.mem_unipotent_iff_blockIndex F (kpRootShape r (K.erase β)) _).mp hm
  have hPQ : (kpRootShape r K).index j b = (kpRootShape r K).index j b' ↔ b = b' := ((kpRootShape r K).index j).injective.eq_iff
  by_cases hsame : blockIndex (kpRootShape r (K.erase β)) ((kpRootShape r K).index j b) = blockIndex (kpRootShape r (K.erase β)) ((kpRootShape r K).index j b')
  · rw [hdiag _ _ hsame, Matrix.one_apply]
    simp only [hPQ]
  · have hcutB : ∀ c ∈ (kpRootShape r K).cuts,
        (((kpRootShape r K).index j b).val ≤ c.val ↔ ((kpRootShape r K).index j b').val ≤ c.val) :=
      (Geometric.blockIndex_eq_iff_cut_sides (kpRootShape r K) _ _).mp
        (by rw [Geometric.blockIndex_index, Geometric.blockIndex_index])
    have hβside : ¬ (((kpRootShape r K).index j b).val ≤ β.val ↔ ((kpRootShape r K).index j b').val ≤ β.val) := by
      intro h
      apply hsame
      rw [Geometric.blockIndex_eq_iff_cut_sides]
      intro c hc'
      by_cases hcβ : c = β
      · rw [hcβ]
        exact h
      · apply hcutB c
        rw [kpRootShape_cuts, Finset.mem_compl, Finset.mem_erase] at hc'
        rw [kpRootShape_cuts, Finset.mem_compl]
        exact fun hcK => hc' ⟨hcβ, hcK⟩
    have hI : blockIndex (kpRootShape r K) ((kpRootShape r K).index i ⟨a, by omega⟩) = i := Geometric.blockIndex_index (kpRootShape r K) i _
    by_cases hji : j = i
    · subst hji
      have hside : ∀ x : Fin ((kpRootShape r K).size j), (((kpRootShape r K).index j x).val ≤ β.val ↔ x.val ≤ a) := by
        intro x
        rw [hβ, ← Fin.le_iff_val_le_val, (Geometric.index_strictMono (kpRootShape r K) j).le_iff_le,
          Fin.le_iff_val_le_val]
      rw [hside b, hside b'] at hβside
      have hlt : b'.val ≤ a ∧ a < b.val := by
        by_cases hb : b.val ≤ a
        · exact absurd ⟨rfl, hb, by omega⟩ hc
        · omega
      have hQP : (kpRootShape r K).index j b' ≤ (kpRootShape r K).index j b :=
        (Geometric.index_strictMono (kpRootShape r K) j).monotone (Fin.le_iff_val_le_val.mpr (by omega))
      have hlt' : blockIndex (kpRootShape r (K.erase β)) ((kpRootShape r K).index j b') < blockIndex (kpRootShape r (K.erase β)) ((kpRootShape r K).index j b) :=
        lt_of_le_of_ne (Geometric.blockIndex_monotone (kpRootShape r (K.erase β)) hQP) (Ne.symm hsame)
      rw [(Geometric.mem_parabolic_iff_blockIndex F (kpRootShape r (K.erase β)) _).mp hpar _ _ hlt',
        Matrix.one_apply_ne]
      intro hbb
      rw [hbb] at hlt
      omega
    · exfalso
      have key : ∀ x : Fin r, blockIndex (kpRootShape r K) x = j → (x.val ≤ β.val ↔ j < i) := by
        intro x hx
        rw [hβ]
        constructor
        · intro hle
          have h := Geometric.blockIndex_monotone (kpRootShape r K) (Fin.le_iff_val_le_val.mpr hle)
          rw [hx, hI] at h
          exact lt_of_le_of_ne h hji
        · intro hlt
          by_contra hgt
          have h := Geometric.blockIndex_monotone (kpRootShape r K)
            (Fin.le_iff_val_le_val.mpr (Nat.le_of_lt (Nat.lt_of_not_le hgt)))
          rw [hx, hI] at h
          exact absurd hlt (not_lt.mpr h)
      exact hβside ((key _ (Geometric.blockIndex_index (kpRootShape r K) j b)).trans
        (key _ (Geometric.blockIndex_index (kpRootShape r K) j b')).symm)

/-- In the situation of `leviEmbedding_entry_eq_of_mem_unipotent_erase`, every block of `m`
other than block `i` is trivial. -/
theorem eq_one_of_leviEmbedding_mem_unipotent_erase {K : Finset (Fin (r - 1))}
    (i : Fin (kpRootShape r K).length) (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i)
    (β : Fin (r - 1)) (hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val)
    (m : (kpRootShape r K).Levi F)
    (hm : (kpRootShape r K).leviEmbedding F m ∈
      (kpRootShape r (K.erase β)).unipotentSubgroup F)
    (j : Fin (kpRootShape r K).length) (hj : j ≠ i) : m j = 1 := by
  apply Units.ext
  rw [Units.val_one]
  ext b b'
  exact leviEmbedding_entry_eq_of_mem_unipotent_erase i a ha β hβ m hm j b b' (fun h => hj h.1)

/-- In the situation of `leviEmbedding_entry_eq_of_mem_unipotent_erase`, block `i` of `m` is
split unipotent at `a`. -/
theorem splitUnipotent_of_leviEmbedding_mem_unipotent_erase {K : Finset (Fin (r - 1))}
    (i : Fin (kpRootShape r K).length) (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i)
    (β : Fin (r - 1)) (hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val)
    (m : (kpRootShape r K).Levi F)
    (hm : (kpRootShape r K).leviEmbedding F m ∈
      (kpRootShape r (K.erase β)).unipotentSubgroup F) :
    SplitUnipotent ((kpRootShape r K).size i) a (m i).val := by
  intro b b' hbb
  exact leviEmbedding_entry_eq_of_mem_unipotent_erase i a ha β hβ m hm i b b'
    (fun h => hbb h.2)

/-- The block-diagonal matrix of a block torus element is diagonal, hence lies in every
standard Levi subgroup of `GL_r`. -/
theorem leviEmbedding_leviTorus_mem_leviSubgroup (B C : BlockShape r) (ϖ : Fˣ)
    (lam : ∀ j : Fin B.length, Fin (B.size j) → ℤ) :
    B.leviEmbedding F (leviTorus B ϖ lam) ∈ C.leviSubgroup F := by
  rw [mem_leviSubgroup_iff_blockIndex]
  intro P Q hPQ
  have hne : P ≠ Q := fun h => hPQ (by rw [h])
  obtain ⟨⟨i, x⟩, rfl⟩ := B.indexEquiv.surjective P
  obtain ⟨⟨j, y⟩, rfl⟩ := B.indexEquiv.surjective Q
  by_cases hij : i = j
  · subst hij
    change B.leviEmbedding F _ (B.index i x) (B.index i y) = 0
    rw [B.leviEmbedding_apply_same]
    change (GeneralLinear.Iwasawa.torus ϖ (lam i) : Matrix _ _ F) x y = 0
    rw [GeneralLinear.Iwasawa.torus_val, Matrix.diagonal_apply_ne]
    intro hxy
    exact hne (by rw [hxy])
  · exact B.leviEmbedding_apply_ne F _ x y hij

end Entries

section Contraction

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r : ℕ}

/-- Conjugation by dominant block torus elements with a deep gap at the coordinates `a`,
`a + 1` of block `i` moves an element of `U_{K∖{β}} ∩ M_K` into any neighbourhood of `1`. -/
theorem exists_gap_conj_mem_of_mem_unipotent_erase {K : Finset (Fin (r - 1))}
    (i : Fin (kpRootShape r K).length) (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i)
    (β : Fin (r - 1)) (hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val)
    {ϖ : Fˣ} (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    (m : (kpRootShape r K).Levi F)
    (hm : (kpRootShape r K).leviEmbedding F m ∈
      (kpRootShape r (K.erase β)).unipotentSubgroup F)
    {O : Set (GeneralLinear r F)} (hO : O ∈ 𝓝 1) :
    ∃ N : ℤ, ∀ lam : ∀ j : Fin (kpRootShape r K).length, Fin ((kpRootShape r K).size j) → ℤ,
      (∀ j, Antitone (lam j)) → N ≤ lam i ⟨a, by omega⟩ - lam i ⟨a + 1, ha⟩ →
      (kpRootShape r K).leviEmbedding F
        (leviTorus (kpRootShape r K) ϖ lam * m * (leviTorus (kpRootShape r K) ϖ lam)⁻¹) ∈ O := by
  have hm' : (kpRootShape r K).leviEmbedding F m⁻¹ ∈ (kpRootShape r (K.erase β)).unipotentSubgroup F := by
    rw [map_inv]
    exact inv_mem hm
  have hcont : Continuous ((kpRootShape r K).leviEmbedding F) := ((kpRootShape r K).leviEmbeddingContinuous F).continuous
  have hOB : (kpRootShape r K).leviEmbedding F ⁻¹' O ∈ 𝓝 (1 : (kpRootShape r K).Levi F) := by
    apply hcont.continuousAt.preimage_mem_nhds
    rw [map_one]
    exact hO
  have hOi : (fun g => Pi.mulSingle i g) ⁻¹' ((kpRootShape r K).leviEmbedding F ⁻¹' O) ∈
      𝓝 (1 : GeneralLinear ((kpRootShape r K).size i) F) := by
    apply (continuous_mulSingle i).continuousAt.preimage_mem_nhds
    rw [Pi.mulSingle_one]
    exact hOB
  obtain ⟨N, hN⟩ := CuspidalSupport.LeviAdmissibility.torus_conj_eventually_mem ha hϖ
    (splitUnipotent_of_leviEmbedding_mem_unipotent_erase i a ha β hβ m hm)
    (splitUnipotent_of_leviEmbedding_mem_unipotent_erase i a ha β hβ m⁻¹ hm') hOi
  refine ⟨N, fun lam hlam hgap => ?_⟩
  rw [CuspidalSupport.LeviAdmissibility.leviTorus_conj_of_eq_one (kpRootShape r K) ϖ lam
    (eq_one_of_leviEmbedding_mem_unipotent_erase i a ha β hβ m hm)]
  exact hN (lam i) (hlam i) hgap

end Contraction

section GapVanishing

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

set_option maxHeartbeats 1600000 in
/-- Deep vanishing on the cover: let `τ` be a cuspidal smooth representation of `M̃_K`, `H` a
compact open subgroup of `M̃_K`, `c ∈ M̃_K` and `w` a vector. For each pair of consecutive
coordinates `a`, `a + 1` of a block `i` of `M_K` there is a bound `N` such that the average over
`H` of `τ(c t) w` vanishes for every lift `t ∈ M̃_K` of a dominant block torus element whose
exponents have gap at least `N` at these coordinates. -/
theorem exists_gap_average_eq_zero (K : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K))
    (hτ : IsKPStandardCuspidal σ D hn K τ) {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ) :
    letI : TopologicalSpace σ.Extension := D.topology
    haveI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (H : OpenSubgroup (kpStandardLevi σ K)) (hH : IsCompact (H : Set (kpStandardLevi σ K)))
      (c : kpStandardLevi σ K) (w : τ) (i : Fin (kpRootShape r K).length) (a : ℕ)
      (ha : a + 1 < (kpRootShape r K).size i),
      ∃ N : ℤ, ∀ (t : kpStandardLevi σ K)
        (lam : ∀ j : Fin (kpRootShape r K).length, Fin ((kpRootShape r K).size j) → ℤ),
        (∀ j, Antitone (lam j)) →
        coveredLeviBlockProjection (kpRootShape r K) σ t = leviTorus (kpRootShape r K) ϖ lam →
        N ≤ lam i ⟨a, by omega⟩ - lam i ⟨a + 1, ha⟩ →
        Compact.averageMap τ.representation τ.isSmooth H hH (τ.representation (c * t) w) = 0 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : T2Space F := LocalFieldTopology.t2Space F
  intro H hH c w i a ha
  have hlt : ((kpRootShape r K).index i ⟨a, by omega⟩).val < r - 1 := by
    have h1 := ((kpRootShape r K).index i ⟨a + 1, ha⟩).isLt
    rw [index_val_succ] at h1
    omega
  let β : Fin (r - 1) := ⟨((kpRootShape r K).index i ⟨a, by omega⟩).val, hlt⟩
  have hβ : β.val = ((kpRootShape r K).index i ⟨a, by omega⟩).val := rfl
  have hJK : K.erase β ⊂ K := Finset.erase_ssubset (mem_of_val_eq_index i a ha β hβ)
  have hk := σ.ker_projection_pow n (fun a => Subtype.ext a.property)
  let s := (blockUnipotentSplitting (kpRootShape r (K.erase β)) n hn (projection σ)
    (projection_surjective σ) σ.ker_projection_le_center hk).default
  have hscont : Continuous s.val := continuous_blockUnipotentSplitting n hn D
    (projection_surjective σ) σ.ker_projection_le_center hk (kpRootShape r (K.erase β))
  have hw : w ∈ Jacquet.Localization.relations τ.representation
      ((kpStandardUnipotent σ D hn (K.erase β)).subgroupOf (kpStandardLevi σ K)) 1 := by
    have hs : Subsingleton ((kpLeviJacquet σ D hn hJK.subset).obj τ) := hτ (K.erase β) hJK
    exact (Jacquet.Localization.mk_eq_zero _ _ _ _).mp (@Subsingleton.elim _ hs _ _)
  unfold Jacquet.Localization.relations at hw
  induction hw using Submodule.span_induction with
  | mem z hz =>
    obtain ⟨⟨u, y⟩, rfl⟩ := hz
    obtain ⟨x, hx⟩ := u.property
    have hmx : (kpRootShape r K).leviEmbedding F
        (coveredLeviBlockProjection (kpRootShape r K) σ u.val) = x.val :=
      (leviEmbedding_coveredLeviBlockProjection (kpRootShape r K) σ u.val).trans
        ((congrArg (projection σ) hx).symm.trans (s.property x))
    have hm : (kpRootShape r K).leviEmbedding F
        (coveredLeviBlockProjection (kpRootShape r K) σ u.val) ∈
          (kpRootShape r (K.erase β)).unipotentSubgroup F := by
      rw [hmx]
      exact x.property
    have hA : IsOpen {z : kpStandardLevi σ K | c * z * c⁻¹ ∈ H} :=
      H.isOpen.preimage ((continuous_const.mul continuous_id).mul continuous_const)
    obtain ⟨Ω, hΩ, hΩA⟩ := isOpen_induced_iff.mp hA
    obtain ⟨O, hO, hOeq⟩ := isOpen_induced_iff.mp (hΩ.preimage hscont)
    have h1O : (1 : GeneralLinear r F) ∈ O := by
      have h1 : (1 : kpStandardLevi σ K) ∈ Subtype.val ⁻¹' Ω := by
        rw [hΩA]
        change c * 1 * c⁻¹ ∈ H
        rw [mul_one, mul_inv_cancel]
        exact H.one_mem
      have h2 : (1 : (kpRootShape r (K.erase β)).unipotentSubgroup F) ∈ s.val ⁻¹' Ω := by
        rw [Set.mem_preimage, map_one]
        exact h1
      rw [← hOeq] at h2
      exact h2
    obtain ⟨N, hN⟩ := exists_gap_conj_mem_of_mem_unipotent_erase i a ha β hβ hϖ
      (coveredLeviBlockProjection (kpRootShape r K) σ u.val) hm (hO.mem_nhds h1O)
    refine ⟨N, fun t lam hlam ht hgap => ?_⟩
    have hpt : projection σ t.val =
        (kpRootShape r K).leviEmbedding F (leviTorus (kpRootShape r K) ϖ lam) :=
      (leviEmbedding_coveredLeviBlockProjection (kpRootShape r K) σ t).symm.trans
        (congrArg _ ht)
    have htM : projection σ t.val ∈ (kpRootShape r (K.erase β)).leviSubgroup F := by
      rw [hpt]
      exact leviEmbedding_leviTorus_mem_leviSubgroup _ _ ϖ lam
    obtain ⟨y', hy'val, hy'⟩ : ∃ y' : (kpRootShape r (K.erase β)).unipotentSubgroup F,
        y'.val = projection σ t.val * x.val * (projection σ t.val)⁻¹ ∧
          t.val * s.val x * t.val⁻¹ = s.val y' :=
      ⟨_, rfl, (blockParabolicTriple (kpRootShape r (K.erase β))).conjugate_radicalLift
        (projection σ) s.val s.property n
        ((kpRootShape r (K.erase β)).unipotentSubgroupPowerEquiv n hn).surjective
        σ.ker_projection_le_center hk ⟨t.val, htM⟩ x⟩
    have hyO : y'.val ∈ O := by
      rw [hy'val, hpt, ← hmx]
      convert hN lam hlam hgap using 1
      rw [map_mul, map_mul, map_inv]
    have hkH : c * (t * u.val * t⁻¹) * c⁻¹ ∈ H := by
      have h2 : y' ∈ s.val ⁻¹' Ω := by
        rw [← hOeq]
        exact hyO
      have h3 : s.val y' ∈ Ω := h2
      have hx' : s.val x = u.val.val := hx
      rw [← hy', hx'] at h3
      have h4 : t * u.val * t⁻¹ ∈ Subtype.val ⁻¹' Ω := h3
      rw [hΩA] at h4
      exact h4
    have hmul : c * t * u.val = (c * (t * u.val * t⁻¹) * c⁻¹) * (c * t) := by
      group
    change Compact.averageMap τ.representation τ.isSmooth H hH
      (τ.representation (c * t) (τ.representation u.val y - (1 : ℂ) • y)) = 0
    rw [one_smul, map_sub, ← Module.End.mul_apply, ← map_mul, hmul, map_mul, Module.End.mul_apply,
      map_sub, sub_eq_zero]
    exact Compact.orbitMean_apply (τ.representation.comp H.toSubgroup.subtype) ⟨_, hkH⟩ _
  | zero => exact ⟨0, fun t lam _ _ _ => by rw [map_zero, map_zero]⟩
  | add x y _ _ hx hy =>
    obtain ⟨N₁, h₁⟩ := hx
    obtain ⟨N₂, h₂⟩ := hy
    refine ⟨max N₁ N₂, fun t lam hlam ht hgap => ?_⟩
    rw [map_add, map_add, h₁ t lam hlam ht (le_of_max_le_left hgap),
      h₂ t lam hlam ht (le_of_max_le_right hgap), add_zero]
  | smul z x _ hx =>
    obtain ⟨N, h⟩ := hx
    exact ⟨N, fun t lam hlam ht hgap => by
      rw [map_smul, map_smul, h t lam hlam ht hgap, smul_zero]⟩

/-- A single gap bound for deep vanishing on the cover, uniform over finitely many translations
and vectors and over all pairs of consecutive coordinates of all blocks. -/
theorem exists_uniform_gap_bound (K : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K))
    (hτ : IsKPStandardCuspidal σ D hn K τ) {ϖ : Fˣ}
    (hϖ : GeneralLinear.Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) ϖ)
    {ι : Type*} [Finite ι] (c : ι → kpStandardLevi σ K) (w : ι → τ) :
    letI : TopologicalSpace σ.Extension := D.topology
    haveI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (H : OpenSubgroup (kpStandardLevi σ K)) (hH : IsCompact (H : Set (kpStandardLevi σ K))),
      ∃ N : ℤ, ∀ (x : ι) (t : kpStandardLevi σ K)
        (lam : ∀ j : Fin (kpRootShape r K).length, Fin ((kpRootShape r K).size j) → ℤ),
        (∀ j, Antitone (lam j)) →
        coveredLeviBlockProjection (kpRootShape r K) σ t = leviTorus (kpRootShape r K) ϖ lam →
        ∀ (i : Fin (kpRootShape r K).length) (a : ℕ) (ha : a + 1 < (kpRootShape r K).size i),
        N ≤ lam i ⟨a, by omega⟩ - lam i ⟨a + 1, ha⟩ →
        Compact.averageMap τ.representation τ.isSmooth H hH
          (τ.representation (c x * t) (w x)) = 0 := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro H hH
  classical
  let f : ι × (Σ i : Fin (kpRootShape r K).length, Fin ((kpRootShape r K).size i)) → ℤ :=
    fun p => if h : p.2.2.val + 1 < (kpRootShape r K).size p.2.1 then
      Classical.choose (exists_gap_average_eq_zero σ D hn K τ hτ hϖ H hH (c p.1) (w p.1) p.2.1
        p.2.2.val h)
    else 0
  obtain ⟨N, hN⟩ := (Set.finite_range f).bddAbove
  refine ⟨N, fun x t lam hlam ht i a ha hgap => ?_⟩
  have hle : f (x, ⟨i, ⟨a, by omega⟩⟩) ≤ N := hN ⟨_, rfl⟩
  have hf : f (x, ⟨i, ⟨a, by omega⟩⟩) = Classical.choose
      (exists_gap_average_eq_zero σ D hn K τ hτ hϖ H hH (c x) (w x) i a ha) :=
    dite_eq_left ha
  rw [hf] at hle
  exact Classical.choose_spec
    (exists_gap_average_eq_zero σ D hn K τ hτ hϖ H hH (c x) (w x) i a ha) t lam hlam ht
    (hle.trans hgap)

end GapVanishing

section CompactSupport

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {r n : ℕ}
  (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
  (D : LocalSplitData (projection σ)) (hn : (n : F) ≠ 0)

/-- The preimage of the product of the integral general linear groups is a compact open
subgroup of `M̃_K`, since the projection of the cover is proper. -/
theorem exists_integral_openSubgroup (hn : (n : F) ≠ 0) (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∃ K₀ : OpenSubgroup (kpStandardLevi σ K), IsCompact (K₀ : Set (kpStandardLevi σ K)) ∧
      ∀ x : kpStandardLevi σ K, x ∈ K₀ ↔
        coveredLeviBlockProjection (kpRootShape r K) σ x ∈
          integralLevi (K := F) (kpRootShape r K) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  let φ : kpStandardLevi σ K →* (kpRootShape r K).Levi F :=
    coveredLeviBlockProjection (kpRootShape r K) σ
  exact ⟨(integralLevi (K := F) (kpRootShape r K)).comap φ
      (continuous_coveredLeviBlockProjection σ D (kpRootShape r K)),
    isCompact_preimage_coveredLeviBlockProjection σ D hn K (isCompact_integralLevi _),
    fun _ => Iff.rfl⟩

/-- Compact open subgroups of `M̃_K` form a basis of neighbourhoods of `1`. -/
theorem kpStandardLevi_exists_compact_openSubgroup_subset (hn : (n : F) ≠ 0)
    (K : Finset (Fin (r - 1))) :
    letI : TopologicalSpace σ.Extension := D.topology
    ∀ U ∈ 𝓝 (1 : kpStandardLevi σ K), ∃ H : OpenSubgroup (kpStandardLevi σ K),
      IsCompact (H : Set (kpStandardLevi σ K)) ∧ (H : Set (kpStandardLevi σ K)) ⊆ U := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  let _ : NonarchimedeanGroup (GeneralLinear r F) :=
    LocalFieldTopology.generalLinear_nonarchimedean F r
  let _ : NonarchimedeanGroup σ.Extension := D.nonarchimedeanGroup
  intro U hU
  obtain ⟨V, hV⟩ := NonarchimedeanGroup.is_nonarchimedean U hU
  obtain ⟨K₀, hK₀, -⟩ := exists_integral_openSubgroup σ D hn K
  exact ⟨V ⊓ K₀, hK₀.of_isClosed_subset (V ⊓ K₀).isClosed fun x hx => hx.2,
    fun x hx => hV hx.1⟩

set_option maxHeartbeats 800000 in
/-- Averaged orbit maps of a cuspidal smooth representation of `M̃_K` have compact support on
`H̃_K`: by the Cartan decomposition and the uniform gap bound, the support lies in finitely
many double cosets `K̃₀ t K̃₀` of torus lifts `t` with bounded gaps and zero block sums. -/
theorem hasCompactSupport_average_kpLeviDeterminantUnit (K : Finset (Fin (r - 1)))
    (τ : letI : TopologicalSpace σ.Extension := D.topology
      SmoothRep.{0, u, v} ℂ (kpStandardLevi σ K))
    (hτ : IsKPStandardCuspidal σ D hn K τ) :
    letI : TopologicalSpace σ.Extension := D.topology
    haveI : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
    ∀ (H : OpenSubgroup (kpStandardLevi σ K)) (hH : IsCompact (H : Set (kpStandardLevi σ K)))
      (v : τ),
      HasCompactSupport (fun g : kpLeviDeterminantUnit σ K =>
        Compact.averageMap τ.representation τ.isSmooth H hH (τ.representation g.val v)) := by
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro H hH v
  classical
  obtain ⟨ϖ, hϖ⟩ := GeneralLinear.Iwasawa.exists_isUniformizingElement F
  obtain ⟨K₀, hK₀, hmemK₀⟩ := exists_integral_openSubgroup σ D hn K
  let B := kpRootShape r K
  let φ : kpStandardLevi σ K →* B.Levi F := coveredLeviBlockProjection B σ
  have hφs : Function.Surjective φ := coveredLeviBlockProjection_surjective σ B
  let lift : B.Levi F → kpStandardLevi σ K := Function.surjInv hφs
  have hlift : ∀ m, φ (lift m) = m := Function.surjInv_eq hφs
  let W := Compact.orbit (τ.representation.comp K₀.toSubgroup.subtype) v
  have : Finite W := Compact.finite_orbit_of_smooth τ.representation τ.isSmooth K₀ hK₀ v
  obtain ⟨C, hC⟩ := hK₀.elim_finite_subcover
    (fun c : kpStandardLevi σ K => (· * c⁻¹) ⁻¹' (H : Set (kpStandardLevi σ K)))
    (fun c => H.isOpen.preimage (continuous_id.mul continuous_const))
    (fun k _ => Set.mem_iUnion.mpr ⟨k, by
      change k * k⁻¹ ∈ H
      rw [mul_inv_cancel]
      exact H.one_mem⟩)
  obtain ⟨N, hN⟩ := exists_uniform_gap_bound σ D hn K τ hτ hϖ (ι := C × W)
    (fun x => x.1.1) (fun x => x.2.1) H hH
  let Λ : Set (∀ j : Fin B.length, Fin (B.size j) → ℤ) :=
    {lam | (∀ j, Antitone (lam j)) ∧
      (∀ j (b : Fin (B.size j)) (h : b.val + 1 < B.size j),
        lam j b - lam j ⟨b.val + 1, h⟩ < N) ∧
      (∀ j, ∑ b, lam j b = 0)}
  have hΛ : Λ.Finite := CuspidalSupport.LeviAdmissibility.finite_zeroSum_boundedGap B N
  let S : Set (kpStandardLevi σ K) :=
    ⋃ lam ∈ Λ, (fun x : kpStandardLevi σ K × kpStandardLevi σ K =>
      x.1 * lift (leviTorus B ϖ lam) * x.2) '' ((K₀ : Set _) ×ˢ (K₀ : Set _))
  have hS : IsCompact S := hΛ.isCompact_biUnion fun lam _ =>
    (hK₀.prod hK₀).image (by fun_prop)
  have hclosed : IsClosed (kpLeviDeterminantUnit σ K : Set (kpStandardLevi σ K)) :=
    (⟨kpLeviDeterminantUnit σ K, isOpen_kpLeviDeterminantUnit σ D K⟩ :
      OpenSubgroup (kpStandardLevi σ K)).isClosed
  apply HasCompactSupport.of_support_subset_isCompact
    (hclosed.isClosedEmbedding_subtypeVal.isCompact_preimage hS)
  intro g hnonzero
  have hcartan := fun j => (GeneralLinear.Cartan.cartanDecomposition F
    (ValuativeRel.ValueGroupWithZero F) (ValuativeRel.valuation F) ϖ hϖ (B.size j)
    (φ g.val j)).exists
  choose lam hlam k₁ hk₁ k₂ hk₂ hfact using hcartan
  have hk₁' : k₁ ∈ integralLevi (K := F) B := (mem_integralLevi B).mpr hk₁
  have hk₂' : k₂ ∈ integralLevi (K := F) B := (mem_integralLevi B).mpr hk₂
  have hfact' : φ g.val = k₁ * leviTorus B ϖ lam * k₂ := funext hfact
  have hsum := AllField.CuspidalSupport.LeviAdmissibility.block_sums_eq_zero_of_determinantUnit_cartan
    B (LocalFieldData.ofInstances F) hϖ g.property hk₁' hk₂' hfact'
  let t := lift (leviTorus B ϖ lam)
  let l₁ := lift k₁
  let l₂ := (l₁ * t)⁻¹ * g.val
  have hl₁ : l₁ ∈ K₀ := by
    refine (hmemK₀ l₁).mpr ?_
    change φ l₁ ∈ integralLevi (K := F) B
    rw [hlift]
    exact hk₁'
  have hl₂ : l₂ ∈ K₀ := by
    refine (hmemK₀ l₂).mpr ?_
    have h : φ l₂ = k₂ := by
      change φ ((l₁ * t)⁻¹ * g.val) = k₂
      rw [map_mul, map_inv, map_mul, hlift, hlift, hfact']
      group
    change φ l₂ ∈ integralLevi (K := F) B
    rw [h]
    exact hk₂'
  have hg : g.val = l₁ * t * l₂ := by
    change g.val = l₁ * t * ((l₁ * t)⁻¹ * g.val)
    group
  obtain ⟨c, hc, hkc⟩ := Set.mem_iUnion₂.mp (hC hl₁)
  have hw : τ.representation l₂ v ∈ W := ⟨⟨l₂, hl₂⟩, rfl⟩
  have heq : Compact.averageMap τ.representation τ.isSmooth H hH (τ.representation g.val v) =
      Compact.averageMap τ.representation τ.isSmooth H hH
        (τ.representation (c * t) (τ.representation l₂ v)) := by
    have hk : g.val = (l₁ * c⁻¹) * (c * t) * l₂ := by
      rw [hg]
      group
    rw [hk, map_mul, map_mul, Module.End.mul_apply, Module.End.mul_apply]
    exact Compact.orbitMean_apply (τ.representation.comp H.toSubgroup.subtype) ⟨_, hkc⟩ _
  have hgap : ∀ j (b : Fin (B.size j)) (h : b.val + 1 < B.size j),
      lam j b - lam j ⟨b.val + 1, h⟩ < N := by
    intro j b h
    by_contra hlarge
    have hz := hN (⟨c, hc⟩, ⟨_, hw⟩) t lam hlam (hlift _) j b.val h (le_of_not_gt hlarge)
    exact hnonzero (heq.trans hz)
  change g.val ∈ S
  exact Set.mem_iUnion₂.mpr ⟨lam, ⟨hlam, hgap, hsum⟩,
    ⟨(l₁, l₂), ⟨hl₁, hl₂⟩, hg.symm⟩⟩

end CompactSupport

/-- Harish-Chandra's theorem, forward direction, for the covered standard Levis `M̃_K` of a
cover of `GL_r(F)`: a cuspidal smooth representation of `M̃_K` has compactly supported
smooth-dual matrix coefficients on `H̃_K`. -/
theorem kpLeviHarishChandraForward : KPLeviHarishChandraForwardStatement.{u, v} := by
  intro F _ _ _ _ r n σ D hn
  let _ : TopologicalSpace σ.Extension := D.topology
  have _ : IsTopologicalGroup σ.Extension := D.isTopologicalGroup
  intro K τ hτ v ℓ hℓ
  let H₀ : OpenSubgroup (kpStandardLevi σ K) :=
    ⟨kpLeviDeterminantUnit σ K, isOpen_kpLeviDeterminantUnit σ D K⟩
  have hℓ' : IsSmoothVector τ.representation.dual ℓ := by
    have h : IsSmoothVector (τ.representation.dual.comp H₀.toSubgroup.subtype) ℓ := hℓ
    exact (isSmoothVector_restrict_open_iff τ.representation.dual H₀ ℓ).mp h
  obtain ⟨H, hH, -, havg⟩ := Compact.exists_dual_averageMap_eq τ.representation τ.isSmooth
    (kpStandardLevi_exists_compact_openSubgroup_subset σ D hn K) ℓ hℓ'
    (U := Set.univ) Filter.univ_mem
  have hc := hasCompactSupport_average_kpLeviDeterminantUnit σ D hn K τ hτ H hH v
  have heq : matrixCoefficient
      (SmoothRep.restrictSubgroup (kpLeviDeterminantUnit σ K) τ).representation ℓ v =
      ℓ ∘ (fun g : kpLeviDeterminantUnit σ K =>
        Compact.averageMap τ.representation τ.isSmooth H hH (τ.representation g.val v)) := by
    funext g
    exact (havg (τ.representation g.val v)).symm
  rw [heq]
  exact hc.comp_left ℓ.map_zero

end Langlands.KazhdanPatterson

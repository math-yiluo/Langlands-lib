import Langlands.Endoscopy.Classification.LocalPrincipalCutRay
import Langlands.Representation.Jacquet.DiagonalIwahoriContraction
import Langlands.Representation.Hecke.CommonInvarianceProof

/-! # Deep levels for a block scalar in general linear coordinates -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PrincipalCuts
open GeneralLinear HarmonicAnalysis Hecke
universe u g b

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} (B : BlockShape n) (c : Fin B.length → Fˣ)
    (hc : ∀ i j, i < j → ValuativeRel.valuation F (c i : F) < ValuativeRel.valuation F (c j : F))

local notation "J" => rankPrincipalLevel F n

private noncomputable def rankOpen (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n j : ℕ) : OpenSubgroup (GeneralLinear n F) :=
  ⟨rankPrincipalLevel F n j, isOpen_rankPrincipalLevel F n j⟩

include hc in
theorem strict_block_ratios (i j : Fin B.length) (hij : i < j) :
    Tendsto (fun k : ℕ => (((c ^ k) i * ((c ^ k) j)⁻¹ : Fˣ) : F)) atTop (𝓝 0) := by
  let := IsTopologicalAddGroup.rightUniformSpace F
  let := isUniformAddGroup_of_addCommGroup (G := F)
  have : MulArchimedean (ValuativeRel.ValueGroupWithZero F) :=
    ValuativeRel.isRankLeOne_iff_mulArchimedean.mp inferInstance
  have ht : Tendsto (fun k : ℕ => (((c i * (c j)⁻¹ : Fˣ) : F)) ^ k) atTop (𝓝 0) :=
    Valued.tendsto_zero_pow_of_v_lt_one (Jacquet.valuation_mul_inv_lt_one.mpr (hc i j hij))
  simpa only [Pi.pow_apply, ← inv_pow, ← mul_pow, Units.val_pow_eq_pow_val] using ht

include hc in
private theorem scalar_contracts {j : ℕ} (hj : 0 < j) :
    Jacquet.IsIwahoriContraction (rankOpen F n j) (B.unipotentSubgroup F) (B.leviSubgroup F)
      (B.oppositeUnipotentSubgroup F) (B.blockScalar F c) := by
  cases n with
  | zero =>
    refine ⟨B.blockScalar_mem_leviSubgroup F c, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro k _
      exact ⟨1, one_mem _, 1, one_mem _, 1, one_mem _, by rw [eq_one_of_rank_zero F k]; simp⟩
    · intro u _
      rw [eq_one_of_rank_zero F (_ * u * _)]
      exact one_mem _
    · intro m _
      rw [eq_one_of_rank_zero F (_ * m * _)]
      exact one_mem _
    · intro l _
      rw [eq_one_of_rank_zero F (_ * l * _)]
      exact one_mem _
    · intro x _
      exact ⟨0, by rw [eq_one_of_rank_zero F (_ * x * _)]; exact one_mem _⟩
    · intro U
      exact ⟨0, fun l _ => by rw [eq_one_of_rank_zero F (_ * l * _)]; exact one_mem _⟩
  | succ m =>
    have he : B.blockScalar F c = Iwasawa.diagonalUnits (fun i => c (B.coordinateBlock i)) := by
      apply Units.ext
      rw [B.coe_blockScalar]
      rfl
    rw [he]
    exact Jacquet.diagonalUnits_isIwahoriContraction B (fun i => c (B.coordinateBlock i))
      (fun i j h => by rw [h]) (fun _ _ h => hc _ _ h) hj

private theorem eventual_preimage {M : LocalGroup.{b}} (ι : M.X →* GeneralLinear n F)
    (hi : IsEmbedding ι) {V : Set M.X} (hV : V ∈ 𝓝 1) :
    ∀ᶠ j : ℕ in atTop, ∀ m, ι m ∈ J j → m ∈ V := by
  rw [hi.isInducing.nhds_eq_comap, map_one, mem_comap] at hV
  obtain ⟨U,hU,h⟩ := hV
  obtain ⟨a,_,ha⟩ := exists_pos_rankPrincipalLevel_subset F n hU
  filter_upwards [eventually_ge_atTop a] with j hj
  exact fun _ hx => h (ha (rankPrincipalLevel_antitone F n hj hx))

private theorem smooth_weight {M : LocalGroup.{b}} (δ : M.X →* ℂ)
    (hδ : {x | δ x = 1} ∈ 𝓝 (1 : M.X)) : IsLocallyConstant δ := by
  refine ((IsLocallyConstant.tfae δ).out 1 2).mpr fun x => ?_
  have ht : Tendsto (fun y : M.X => y * x⁻¹) (𝓝 x) (𝓝 1) := by
    have ht := (show Continuous (fun y : M.X => y * x⁻¹) by fun_prop).tendsto x
    simpa only [mul_inv_cancel] using ht
  filter_upwards [ht hδ] with y hy
  change δ (y * x⁻¹) = 1 at hy
  have h := congrArg (fun z => z * δ x) hy
  simpa only [← map_mul, inv_mul_cancel_right, one_mul] using h

include hc in
theorem eventually_deep {M : LocalGroup.{b}} (ι : M.X →* GeneralLinear n F)
    (hi : IsClosedEmbedding ι) (hr : ι.range = B.leviSubgroup F)
    (δ : M.X →* ℂ) (hδ : {x | δ x = 1} ∈ 𝓝 (1 : M.X))
    (z : Subgroup.center M.X) (hz : ι z.val = B.blockScalar F c) (φ : SchwartzBruhat M.X) :
    ∀ᶠ j in atTop, ∃ D : Jacquet.DeepLevel ι (B.unipotentSubgroup F) δ z φ,
      D.K.toSubgroup = J j ∧ IsCompact (ι ⁻¹' (D.K : Set (GeneralLinear n F))) := by
  classical
  obtain ⟨U,_,_,hu⟩ := TestFunction.commonCompactOpenBiInvariance M.X {φ} ⊤
  filter_upwards [eventually_gt_atTop 0, eventual_preimage (M := M) ι hi.isEmbedding
    (inter_mem (U.isOpen.mem_nhds U.one_mem) hδ)] with j hj hh
  have hl : (J j).comap ι ≤ U.toSubgroup := fun _ h => (hh _ h).1
  refine ⟨⟨hi.continuous, ?_, smooth_weight (M := M) δ hδ, rankOpen F n j,
    isCompact_rankPrincipalLevel F n j, B.oppositeUnipotentSubgroup F, ?_, fun m hm => (hh m hm).2,
    TestFunction.biInvariant_antitone hl hl (hu φ (by simp))⟩, rfl, ?_⟩
  · rw [hr]
    exact B.leviSubgroup_le_normalizer_unipotentSubgroup F
  · rw [hr,hz]
    exact scalar_contracts B c hc hj
  · exact hi.isCompact_preimage (isCompact_rankPrincipalLevel F n j)

theorem nonarch_of_matrix_embedding {M : LocalGroup.{b}} (ι : M.X →* GeneralLinear n F)
    (hi : IsEmbedding ι) : NonarchimedeanGroup M.X where
  is_nonarchimedean U hU := by
    obtain ⟨j,hj⟩ := (eventual_preimage (M := M) ι hi hU).exists
    exact ⟨OpenSubgroup.comap ι hi.continuous (rankOpen F n j), fun x hx => hj x hx⟩

include hc in
theorem blockLevels_of_equiv {G : LocalGroup.{g}} {M : LocalGroup.{b}}
    {θ : MulAut G.X} {τ : MulAut M.X} (P : Descent G θ M τ) (ρ : G.X ≃ₜ* GeneralLinear n F)
    (K : OpenSubgroup G.X) (d : ℕ) (hd : 0 < d)
    (hlevi : ∀ g, g ∈ P.chart.i.toMonoidHom.range ↔ ρ g ∈ B.leviSubgroup F)
    (hu : ∀ g, g ∈ P.chart.U ↔ ρ g ∈ B.unipotentSubgroup F)
    (hu' : ∀ g, θ g ∈ P.chart.U ↔ g ∈ P.chart.U)
    (hl : ∀ g, ρ (θ g) ∈ B.oppositeUnipotentSubgroup F ↔ ρ g ∈ B.oppositeUnipotentSubgroup F)
    (hi : ∀ g, g ∈ K ↔ ρ g ∈ J d)
    (hs : ∀ j, 0 < j → ∀ g, ρ (θ g) ∈ J j ↔ ρ g ∈ J j) :
    P.BlockLevels B (⟨ρ.toMonoidHom, ρ.continuous⟩ : G.X →ₜ* GeneralLinear n F) K d ∧
      IsCompact (K : Set G.X) := by
  have he : (K : Set G.X) = ρ ⁻¹' (J d : Set (GeneralLinear n F)) := Set.ext hi
  refine ⟨⟨ρ.toHomeomorph.isEmbedding, hlevi, hu, hu', hl, hi,
    fun j hj => hs j (hd.trans_le hj), ?_⟩, by
      rw [he]
      exact ρ.toHomeomorph.isClosedEmbedding.isCompact_preimage (isCompact_rankPrincipalLevel F n d)⟩
  intro j hj g hg
  obtain ⟨l,hl,m,hm,u,hu,he⟩ := (scalar_contracts B c hc (hd.trans_le hj)).factor (ρ g) hg
  refine ⟨ρ.symm l, ρ.symm m, ρ.symm u, ?_⟩
  change ρ (ρ.symm l) ∈ J j ∧ ρ (ρ.symm l) ∈ B.oppositeUnipotentSubgroup F ∧
    ρ (ρ.symm m) ∈ J j ∧ ρ (ρ.symm m) ∈ B.leviSubgroup F ∧
    ρ (ρ.symm u) ∈ J j ∧ ρ (ρ.symm u) ∈ B.unipotentSubgroup F ∧
    g = ρ.symm l * ρ.symm m * ρ.symm u
  simp only [ρ.apply_symm_apply]
  exact ⟨hl.1, hl.2, hm.1, hm.2, hu.1, hu.2, ρ.injective (by
    simp only [map_mul, ρ.apply_symm_apply]; exact he)⟩

end Langlands.Endoscopy.Classification.PrincipalCuts

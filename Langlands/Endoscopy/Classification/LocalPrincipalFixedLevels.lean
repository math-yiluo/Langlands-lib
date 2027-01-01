import Langlands.Endoscopy.Classification.LocalPrincipalOrdinaryRay
import Langlands.Endoscopy.Classification.LocalPrincipalCutDepth

/-! # Descent of principal level factors to a matrix fixed group -/

open Filter Topology
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent.FixedBlocks
open GeneralLinear HarmonicAnalysis
universe u g b

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {G : LocalGroup.{g}} {M : LocalGroup.{b}} {P : Descent G 1 M 1} {n : ℕ}
    {B : BlockShape n} {ρ : G.X →ₜ* GeneralLinear n F} {σ : GeneralLinear n F →* GeneralLinear n F}
    (H : P.FixedBlocks B ρ σ)

local notation "J" => rankPrincipalLevel F n
local notation "O" => B.oppositeUnipotentSubgroup F
local notation "D" => B.leviSubgroup F
local notation "U" => B.unipotentSubgroup F

include H in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem fixed_factors {l m u : GeneralLinear n F} (hl : l ∈ O) (hm : m ∈ D)
    (hu : u ∈ U) (g : G.X) (he : ρ g = l * m * u) :
    σ l = l ∧ σ m = m ∧ σ u = u := by
  have hf := H.fixed g
  rw [he, map_mul, map_mul] at hf
  let t := B.iwahoriProduct F ⊤
  have ht : t (⟨σ l, Subgroup.mem_top _, H.lower l hl⟩, ⟨σ m, Subgroup.mem_top _, H.diagonal m hm⟩,
      ⟨σ u, Subgroup.mem_top _, H.upper u hu⟩) =
      t (⟨l, Subgroup.mem_top _, hl⟩, ⟨m, Subgroup.mem_top _, hm⟩, ⟨u, Subgroup.mem_top _, hu⟩) :=
    Subtype.ext hf
  have h := B.iwahoriProduct_injective F ⊤ ht
  exact ⟨congrArg (fun x => x.1.val) h, congrArg (fun x => x.2.1.val) h,
    congrArg (fun x => x.2.2.val) h⟩

noncomputable def principal (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] (n j : ℕ) : OpenSubgroup (GeneralLinear n F) :=
  ⟨rankPrincipalLevel F n j, isOpen_rankPrincipalLevel F n j⟩

noncomputable def pull (ρ : G.X →ₜ* GeneralLinear n F) (j : ℕ) : OpenSubgroup G.X :=
  OpenSubgroup.comap ρ.toMonoidHom ρ.continuous (principal F n j)

theorem small_levels {V : Set (GeneralLinear n F)} (hV : V ∈ 𝓝 1) :
    ∀ᶠ j in atTop, (J j : Set (GeneralLinear n F)) ⊆ V := by
  obtain ⟨d,_,hd⟩ := exists_pos_rankPrincipalLevel_subset F n hV
  exact (eventually_ge_atTop d).mono fun j hj _ h => hd (rankPrincipalLevel_antitone F n hj h)

variable {c : Fin B.length → Fˣ}
    (hc : ∀ i j, i < j → ValuativeRel.valuation F (c i : F) < ValuativeRel.valuation F (c j : F))

include hc in
private theorem matrix_level {j : ℕ} (hj : 0 < j) :
    Jacquet.IsIwahoriContraction (principal F n j) U D O (B.blockScalar F c) := by
  cases n with
  | zero =>
    have h (S : Subgroup (GeneralLinear 0 F)) (g) : g ∈ S := by
      rw [eq_one_of_rank_zero F g]
      exact S.one_mem
    exact ⟨h _ _, fun g _ => ⟨1,h _ _,1,h _ _,g,h _ _, by simp⟩, fun _ _ => h _ _,
      fun _ _ => h _ _, fun _ _ => h _ _, fun _ _ => ⟨0,h _ _⟩, fun L => ⟨0,fun _ _ => h L.toSubgroup _⟩⟩
  | succ m =>
    have he : B.blockScalar F c = Iwasawa.diagonalUnits (fun i => c (B.coordinateBlock i)) := by
      apply Units.ext
      rw [B.coe_blockScalar]
      rfl
    rw [he]
    exact Jacquet.diagonalUnits_isIwahoriContraction B (fun i => c (B.coordinateBlock i))
      (fun i j h => by rw [h]) (fun _ _ h => hc _ _ h) hj

include H hc in
theorem levels : ∀ᶠ j in atTop, P.BlockLevels B ρ (pull ρ j) j := by
  obtain ⟨d,_,hd⟩ := exists_pos_rankPrincipalLevel_subset F n H.near
  filter_upwards [eventually_ge_atTop d, eventually_gt_atTop 0] with j hj hj'
  refine ⟨H.embedding.isEmbedding, H.levi, H.radical, fun _ => Iff.rfl, fun _ => Iff.rfl,
    fun _ => Iff.rfl, fun _ _ _ => Iff.rfl, ?_⟩
  intro k hk g hg
  obtain ⟨l,hl,m,hm,u,hu,he⟩ := (matrix_level hc (hj'.trans_le hk)).factor (ρ g) hg
  obtain ⟨hle,hme,hue⟩ := H.fixed_factors hl.2 hm.2 hu.2 g he
  have lift (x) (hx : x ∈ J k) : σ x = x → x ∈ ρ.toMonoidHom.range :=
    hd (rankPrincipalLevel_antitone F n (hj.trans hk) hx)
  obtain ⟨l',hl'⟩ := lift l hl.1 hle
  obtain ⟨m',hm'⟩ := lift m hm.1 hme
  obtain ⟨u',hu'⟩ := lift u hu.1 hue
  change ρ l' = l at hl'
  change ρ m' = m at hm'
  change ρ u' = u at hu'
  refine ⟨l',m',u',?_⟩
  rw [hl',hm',hu']
  exact ⟨hl.1,hl.2,hm.1,hm.2,hu.1,hu.2,H.embedding.injective (by
    rw [map_mul, map_mul, hl', hm', hu', he])⟩

include H hc in
theorem contraction {a : M.X} (ha : ρ (P.chart.i a) = B.blockScalar F c)
    {j : ℕ} (hj : 0 < j) (h : P.BlockLevels B ρ (pull ρ j) j) :
    Jacquet.IsIwahoriContraction (pull ρ j) P.chart.U P.chart.i.toMonoidHom.range
      ((B.oppositeUnipotentSubgroup F).comap ρ.toMonoidHom) (P.chart.i a) := by
  have hC := matrix_level hc hj
  rw [← ha] at hC
  refine ⟨⟨a,rfl⟩, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro g hg
    obtain ⟨l,m,u,hl,hl',hm,hm',hu,hu',he⟩ := h.factor j le_rfl g hg
    exact ⟨l,⟨hl,hl'⟩,m,⟨hm,(H.levi _).mpr hm'⟩,u,⟨hu,(H.radical _).mpr hu'⟩,he⟩
  · intro u hu
    have he := hC.upper (ρ u) ⟨hu.1,(H.radical u).mp hu.2⟩
    rw [← map_inv, ← map_mul, ← map_mul] at he
    exact ⟨he.1,(H.radical _).mpr he.2⟩
  · intro m hm
    have he := hC.levi (ρ m) ⟨hm.1,(H.levi m).mp hm.2⟩
    rw [← map_inv, ← map_mul, ← map_mul] at he
    exact ⟨he.1,(H.levi _).mpr he.2⟩
  · intro l hl
    have he := hC.lower (ρ l) ⟨hl.1,hl.2⟩
    rw [← map_inv, ← map_mul, ← map_mul] at he
    exact ⟨he.1,he.2⟩
  · intro u hu
    obtain ⟨k,hk⟩ := hC.exhaust (ρ u) ((H.radical _).mp hu)
    refine ⟨k,?_⟩
    change ρ (P.chart.i a ^ k * u * (P.chart.i a ^ k)⁻¹) ∈ J j
    rw [map_mul, map_mul, map_inv, map_pow]
    exact hk
  · intro L
    have hL : (L : Set G.X) ∈ 𝓝 1 := L.isOpen.mem_nhds L.one_mem
    rw [H.embedding.isInducing.nhds_eq_comap, map_one, mem_comap] at hL
    obtain ⟨V,hV,hsub⟩ := hL
    obtain ⟨d,hd⟩ := (small_levels hV).exists
    obtain ⟨k,hk⟩ := hC.contract (principal F n d)
    refine ⟨k, fun l hl => hsub (hd ?_)⟩
    change ρ ((P.chart.i a ^ k)⁻¹ * l * P.chart.i a ^ k) ∈ J d
    rw [map_mul, map_mul, map_inv, map_pow]
    exact hk _ ⟨hl.1,hl.2⟩

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent.FixedBlocks

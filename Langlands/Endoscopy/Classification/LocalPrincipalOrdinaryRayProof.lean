import Langlands.Endoscopy.Classification.LocalPrincipalFixedLevels
import Langlands.Endoscopy.Classification.LocalPrincipalBlockChamber

/-! # Central lifts and ordinary chambers in matrix fixed groups -/

open Filter Topology
open scoped Pointwise
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open GeneralLinear HarmonicAnalysis Hecke
universe u g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} (P : Descent G 1 M 1)

private theorem closed_levi : IsClosedEmbedding P.chart.i := by
  have h : IsClosedEmbedding (fun m : M.X => (m,(1 : P.chart.U))) := by
    refine ⟨isEmbedding_prodMkLeft _, ?_⟩
    have he : Set.range (fun m : M.X => (m,(1 : P.chart.U))) =
        Prod.snd ⁻¹' ({1} : Set P.chart.U) := by
      ext ⟨m,u⟩
      simp [eq_comm]
    rw [he]
    exact isClosed_singleton.preimage continuous_snd
  have he := P.chart.product.comp h
  have hf : (fun m : M.X => (TwistedSpace.ofAut (1 : MulAut G.X)).right (P.chart.j m) 1) =
      P.chart.i := by
    funext m
    change P.chart.j m * (1 : MulAut G.X) 1 = _
    rw [map_one, mul_one, P.inclusion]
  rw [← hf]
  exact he

private theorem uniform_strict {K : OpenSubgroup G.X} (hK : IsCompact (P.level K : Set M.X))
    (a : Subgroup.center M.X)
    (hray : ∀ (ψ : SchwartzBruhat M.X) (T : Set M.X), IsCompact T →
      (∀ h, ψ h ≠ 0 → ∀ m, m * h⁻¹ ∈ P.level K → m ∈ T) →
      ∀ᶠ k : ℕ in atTop, P.OnRay K ψ (a.val ^ k) ((fun m => a.val ^ k * m) '' T))
    (S : Set M.X) (hS : IsCompact S) :
    ∀ᶠ k : ℕ in atTop, ∀ h ∈ S, P.StrictAt K (a.val ^ k * h) := by
  classical
  let T := (P.level K : Set M.X) * S
  have ht : IsCompact T := hK.mul hS
  have ho : IsOpen T := (P.level K).isOpen.mul_right
  let ψ := TestFunction.characteristic (show IsClopen T from ⟨ht.isClosed,ho⟩) ht
  have hψ (h : M.X) : ψ h ≠ 0 ↔ h ∈ T := by
    change T.indicator (fun _ => (1 : ℂ)) h ≠ 0 ↔ _
    by_cases hh : h ∈ T <;> simp [hh]
  have hcover : ∀ h, ψ h ≠ 0 → ∀ m, m * h⁻¹ ∈ P.level K → m ∈ T := by
    intro h hh m hm
    obtain ⟨u,hu,s,hs,rfl⟩ := (hψ h).mp hh
    refine ⟨_,(P.level K).mul_mem hm hu,s,hs,?_⟩
    change m * (u * s)⁻¹ * u * s = m
    rw [mul_assoc, inv_mul_cancel_right]
  filter_upwards [hray ψ T ht hcover] with k hk
  intro h hh
  exact (hk.2 h ((hψ h).mpr ⟨1,(P.level K).one_mem,h,hh,one_mul _⟩)).1

namespace FixedBlocks
variable {P} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {n : ℕ} {B : BlockShape n} {ρ : G.X →ₜ* GeneralLinear n F} {σ : GeneralLinear n F →* GeneralLinear n F}
    (H : P.FixedBlocks B ρ σ)

include H in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem central (c : Fin B.length → Fˣ) (h : B.blockScalar F c ∈ ρ.toMonoidHom.range) :
    ∃ a : Subgroup.center M.X, ρ (P.chart.i a.val) = B.blockScalar F c := by
  obtain ⟨g,hg⟩ := h
  change ρ g = B.blockScalar F c at hg
  obtain ⟨a,ha⟩ := (H.levi g).mpr (hg.symm ▸ B.blockScalar_mem_leviSubgroup F c)
  change P.chart.i a = g at ha
  have he := (congrArg ρ ha).trans hg
  refine ⟨⟨a,Subgroup.mem_center_iff.mpr ?_⟩,he⟩
  intro m
  apply P.chart.inj
  apply H.embedding.injective
  have hm := (H.levi (P.chart.i m)).mp ⟨m,rfl⟩
  obtain ⟨l,hl⟩ := hm
  rw [map_mul, map_mul, map_mul, map_mul, he, ← hl]
  have hcomm := congrArg (B.leviEmbedding F) (B.blockScalarLevi_commute F c l).symm
  rw [map_mul, map_mul] at hcomm
  exact hcomm

include H in
omit [ValuativeRel F] [IsNonarchimedeanLocalField F] in
private theorem normalizes : P.chart.i.toMonoidHom.range ≤ Subgroup.normalizer P.chart.U := by
  intro g hg
  have h := B.leviSubgroup_le_normalizer_unipotentSubgroup F ((H.levi g).mp hg)
  apply Subgroup.mem_normalizer_iff.mpr
  intro u
  rw [H.radical, H.radical, map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp h _

private theorem weight_smooth (δ : M.X →* ℂ) (hδ : {m | δ m = 1} ∈ 𝓝 (1 : M.X)) :
    IsLocallyConstant δ := by
  refine ((IsLocallyConstant.tfae δ).out 1 2).mpr fun x => ?_
  have ht : Tendsto (fun y : M.X => y * x⁻¹) (𝓝 x) (𝓝 1) := by
    simpa only [mul_inv_cancel] using
      (show Continuous (fun y : M.X => y * x⁻¹) by fun_prop).tendsto x
  filter_upwards [ht hδ] with y hy
  change δ (y * x⁻¹) = 1 at hy
  simpa only [← map_mul, inv_mul_cancel_right, one_mul] using congrArg (fun z => z * δ x) hy

include H in
private theorem deep (c : Fin B.length → Fˣ)
    (hc : ∀ i j, i < j → ValuativeRel.valuation F (c i : F) < ValuativeRel.valuation F (c j : F))
    (a : Subgroup.center M.X) (ha : ρ (P.chart.i a.val) = B.blockScalar F c)
    (δ : M.X →* ℂ) (hδ : {m | δ m = 1} ∈ 𝓝 (1 : M.X)) (φ : SchwartzBruhat M.X) :
    ∀ᶠ j : ℕ in atTop, ∃ C : Jacquet.DeepLevel P.chart.i.toMonoidHom P.chart.U δ a φ,
      (∀ g, g ∈ C.K ↔ ρ g ∈ rankPrincipalLevel F n j) ∧ P.BlockLevels B ρ C.K j := by
  classical
  obtain ⟨V,_,_,hv⟩ := TestFunction.commonCompactOpenBiInvariance M.X {φ} ⊤
  have hi := H.embedding.comp (closed_levi P)
  have hn := inter_mem (V.isOpen.mem_nhds V.one_mem) hδ
  rw [hi.isInducing.nhds_eq_comap, Function.comp_apply, map_one, map_one, mem_comap] at hn
  obtain ⟨T,hT,hsub⟩ := hn
  filter_upwards [H.levels hc, eventually_gt_atTop 0, small_levels hT] with j hj hj' hsmall
  have hle : (pull ρ j).toSubgroup.comap P.chart.i.toMonoidHom ≤ V.toSubgroup :=
    fun _ hm => (hsub (hsmall hm)).1
  exact ⟨⟨P.chart.i.continuous,H.normalizes,weight_smooth (M := M) δ hδ,pull ρ j,
    H.embedding.isCompact_preimage (isCompact_rankPrincipalLevel F n j),
    _, H.contraction hc ha hj' hj,fun _ hm => (hsub (hsmall hm)).2,
    TestFunction.biInvariant_antitone hle hle (hv φ (by simp))⟩,fun _ => Iff.rfl,hj⟩
end FixedBlocks

theorem ordinaryRay : OrdinaryRayStatement.{u,g,b} := by
  intro F _ _ _ _ G M P n B ρ σ H c hmem hc
  obtain ⟨a,ha⟩ := H.central c hmem
  refine ⟨a,ha,?_⟩
  intro δ hδ φ
  obtain ⟨π,hπ⟩ := Iwasawa.exists_isUniformizingElement F
  filter_upwards [H.deep c hc a ha δ hδ φ] with j hj
  obtain ⟨C,hK,hB⟩ := hj
  have hcomp : IsCompact (P.level C.K : Set M.X) := (closed_levi P).isCompact_preimage C.compact
  have hpow (k : ℕ) : ρ (P.chart.i (a ^ k).val) = B.blockScalar F (c ^ k) := by
    rw [Subgroup.coe_pow, map_pow, map_pow, ha, map_pow]
  have h := blockChamber P B ρ C.K j hB C.compact (fun _ => rfl) π hπ
    (fun k => a ^ k) (fun k => c ^ k) (fun _ => rfl) hpow (strict_block_ratios B c hc)
  refine ⟨C,hK,hcomp,uniform_strict P hcomp a ?_,?_⟩
  · intro ψ T ht hcover
    exact (h ψ T ht hcover).mono fun _ hk => hk.1
  · intro S hS hφ
    refine h φ S hS ?_
    intro x hx m hm
    have he := C.invariant.1 ⟨m * x⁻¹,hm⟩ x
    change φ (m * x⁻¹ * x) = φ x at he
    rw [inv_mul_cancel_right] at he
    exact hφ m (he ▸ hx)

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent

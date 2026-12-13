import Langlands.Representation.RealReductive.CompactCartanCoverParameter
import Langlands.Representation.RealReductive.CompactCartanCoverModule

noncomputable section
set_option autoImplicit false
open scoped TensorProduct
namespace Langlands.RealReductive.IsCompactCartanCover
open RealReductiveGroup
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

local notation "F" => formEquiv e
local notation "J" => hp.complexLieEquiv

section
variable (e)

/-- The bijection on unordered partitions obtained by lifting each part. -/
def partitionEquiv (N : Set (𝔱 →ₗ[ℝ] ℂ)) (β : 𝔱 →ₗ[ℝ] ℂ) :
    {m : Multiset (𝔱 →ₗ[ℝ] ℂ) // (∀ α ∈ m, α ∈ N) ∧ m.sum = β} ≃
    {m : Multiset (𝔰 →ₗ[ℝ] ℂ) // (∀ α ∈ m, α ∈ F '' N) ∧ m.sum = F β} := by
  let E : Multiset (𝔱 →ₗ[ℝ] ℂ) ≃ Multiset (𝔰 →ₗ[ℝ] ℂ) :=
    { toFun := Multiset.map F
      invFun := Multiset.map (F).symm
      left_inv := fun m => by simp [Multiset.map_map]
      right_inv := fun m => by simp [Multiset.map_map] }
  refine E.subtypeEquiv fun m => ?_
  change _ ↔ (∀ α ∈ m.map F, α ∈ F '' N) ∧ (m.map F).sum = F β
  rw [← map_multiset_sum, (F).injective.eq_iff]
  apply and_congr_left'
  constructor
  · intro hm α ha
    obtain ⟨γ, hg, rfl⟩ := Multiset.mem_map.mp ha
    exact Set.mem_image_of_mem _ (hm γ hg)
  · intro hm α ha
    obtain ⟨γ, hg, he⟩ := hm (F α) (Multiset.mem_map.mpr ⟨α, ha, rfl⟩)
    exact (F).injective he ▸ hg

theorem partitions_eq (N : Set (𝔱 →ₗ[ℝ] ℂ)) (β : 𝔱 →ₗ[ℝ] ℂ) :
    blattnerPartitions (F '' N) (F β) = blattnerPartitions N β :=
  Nat.card_congr (partitionEquiv e N β).symm

end

variable (X : GKModule.{u,v,w} S)
include hp

theorem highestWeightSpace_eq (C : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ) :
    R.compactCartanHighestWeightSpace C (hp.descendLie X) ν =
      S.compactCartanHighestWeightSpace (F '' C) X.lieAction (F ν) := by
  ext x
  rw [R.mem_compactCartanHighestWeightSpace, S.mem_compactCartanHighestWeightSpace,
    R.mem_compactCartanWeightSpace, S.mem_compactCartanWeightSpace, Set.forall_mem_image]
  apply and_congr
  · rw [e.surjective.forall]
    apply forall_congr'
    intro Y
    rw [← hp.lieEquiv_apply, ← hp.complexLieEquiv_tmul, hp.descendLie_apply, formEquiv_apply]
  · apply forall_congr'
    intro α
    apply forall_congr'
    intro _
    rw [← hp.map_rootSpace]
    constructor
    · intro h Y hy
      simpa only [hp.descendLie_apply] using h (J Y) ⟨Y, hy, rfl⟩
    · rintro h _ ⟨Y, hy, rfl⟩
      change hp.descendLie X (J Y) x = 0
      rw [hp.descendLie_apply, h Y hy]

variable [ConnectedSpace G] [ConnectedSpace H]

theorem integral_of_highestWeightSpace_ne_bot (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    (hx : S.HasBlattnerSpectrum 𝔰 (F lam) X.lieAction) (ν : 𝔱 →ₗ[ℝ] ℂ)
    (hne : S.compactCartanHighestWeightSpace
      (S.compactPositiveRoots (S.positiveRootsOfForm 𝔰 (F lam))) X.lieAction (F ν) ≠ ⊥) :
    R.IsAnalyticallyIntegral 𝔱 ν := by
  obtain ⟨hl', hr'⟩ := hp.pullback_parameter ht hs hl hr
  obtain ⟨L, hL, he⟩ := (blattnerBottomWeight S 𝔰 hs (F lam) hl' hr' X.Space X.lieAction hx).2
    (F ν) hne
  let P := R.positiveRootsOfForm 𝔱 lam
  let C := R.compactPositiveRoots P
  let b := lam + rho P - (2 : ℝ) • rho C
  have hP := (compactCartanCharacterData R 𝔱 ht).2.2.2.1 lam hr
  have hi := R.isAnalyticallyIntegral_sub_rho_positiveRootsOfForm ht
    (compactCartanCharacterData R) (compactCartanRootNegation R) hr hl
  have hb : R.IsCompactCartanDominantIntegralWeight 𝔱 P b := by
    have h := R.isCompactCartanDominantIntegralWeight_via_identityComponent ht hP
      (fun _ h => h.2.le) hi (fun α _ hα => hr α hα.1)
    simpa only [compactCartanLowestKTypeWeight, two_nsmul, two_smul, b, C] using h
  have hf : P.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset fun _ h => h.1
  have hc : C.Finite := hf.subset fun _ h => h.1
  have hb' : F b = F lam + F (rho P) - (2 : ℝ) • F (rho C) := by
    simp only [b, two_smul, map_sub, map_add]
  rw [hp.positiveRootsOfForm_eq ht hs, hp.compactPositiveRoots_eq, rho_image e hf,
    rho_image e hc, ← hb'] at he
  have hν := congrArg (F).symm he
  rw [map_add, LinearEquiv.symm_apply_apply, LinearEquiv.symm_apply_apply] at hν
  rw [hν]
  apply (R.analyticallyIntegralForms 𝔱).add_mem hb.2
  clear he hν
  induction L with
  | nil => simp
  | cons α L ih =>
    rw [List.sum_cons, map_add]
    refine (R.analyticallyIntegralForms 𝔱).add_mem ?_ (ih fun β h => hL β (List.mem_cons_of_mem _ h))
    apply R.isAnalyticallyIntegral_of_isRoot ht
    apply (hp.isRoot_iff _).mp
    rw [LinearEquiv.apply_symm_apply]
    exact (hL α (List.mem_cons_self ..)).1

theorem spectrum_descend (ht : R.IsCompactCartan 𝔱) (hs : S.IsCompactCartan 𝔰)
    {lam : 𝔱 →ₗ[ℝ] ℂ} (hl : R.IsHarishChandraParameter 𝔱 lam) (hr : R.IsRegularParameter 𝔱 lam)
    (hx : S.HasBlattnerSpectrum 𝔰 (F lam) X.lieAction) :
    R.HasBlattnerSpectrum 𝔱 lam (hp.descendLie X) := by
  let P := R.positiveRootsOfForm 𝔱 lam
  let C := R.compactPositiveRoots P
  let P' := S.positiveRootsOfForm 𝔰 (F lam)
  let C' := S.compactPositiveRoots P'
  have hP : P' = F '' P := hp.positiveRootsOfForm_eq ht hs lam
  have hC : C' = F '' C := by rw [show C' = S.compactPositiveRoots P' from rfl, hP,
    hp.compactPositiveRoots_eq]
  have hf : P.Finite := (compactCartanCharacterData R 𝔱 ht).2.2.1.subset fun _ h => h.1
  have hc : C.Finite := hf.subset fun _ h => h.1
  let W := hp.weylEquiv ht hs
  have hint := hp.integral_of_highestWeightSpace_ne_bot X ht hs hl hr hx
  obtain ⟨act, sgn, ha, hm⟩ := hx
  refine ⟨fun w ν => (F).symm (act (W.symm w) (F ν)), fun w => sgn (W.symm w), ?_, ?_⟩
  · intro n hn hn'
    obtain ⟨m, rfl⟩ := hp.surjective_normalizerProjection n
    have hw : W.symm (QuotientGroup.mk (hp.normalizerProjection m)) = QuotientGroup.mk m :=
      W.symm_apply_apply (QuotientGroup.mk m)
    dsimp only
    rw [hw]
    let M := weylNormalizer (Subgroup.connectedComponentOfOne H) (S.compactCartanSubgroup 𝔰)
    have hd := compactCartanCharacterData S 𝔰 hs
    have hy := hd.2.1 _ m.property
    have hy' := hd.2.1 _ (M.inv_mem m.property)
    obtain ⟨hact, hsgn⟩ := ha m hy hy'
    constructor
    · funext ν
      rw [hact, hp.weylAct_formEquiv m hy' hn', LinearEquiv.symm_apply_apply]
      rfl
    · exact hsgn.trans (hp.det_adjoint_restrict m hy hn).symm
  · intro ν
    have hu := hp.highestWeightSpace_eq X C ν
    rw [← hC] at hu
    dsimp only
    rw [hu]
    obtain ⟨hfd, hzero, hmul⟩ := hm (F ν)
    have hdom : S.IsDominant 𝔰 C' (F ν) ↔ R.IsDominant 𝔱 C ν := by
      dsimp only [C']
      rw [hP, hp.isDominant_compactPositiveRoots_iff ht hs]
    refine ⟨hfd, ?_, ?_⟩
    · intro h
      by_contra hne
      apply h
      refine ⟨hdom.mp ?_, hint ν hne⟩
      exact (not_not.mp (mt hzero hne)).1
    · intro h
      rw [hmul ⟨hdom.mpr h.1, hp.pullback_integral h.2⟩, ← finsum_comp_equiv W.symm.toEquiv]
      apply congrArg finsum
      funext w
      change sgn (W.symm w) * (blattnerPartitions (P' \ C')
        (act (W.symm w) (F ν + rho C') - (F lam + (rho P' - rho C'))) : ℤ) = _
      rw [hP, hC, ← Set.image_sdiff (F).injective, rho_image e hf, rho_image e hc,
        ← map_add, ← map_sub, ← map_add, ← (F).apply_symm_apply (act _ _), ← map_sub,
        partitions_eq, LinearEquiv.symm_apply_apply]

end Langlands.RealReductive.IsCompactCartanCover

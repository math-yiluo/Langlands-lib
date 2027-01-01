import Langlands.Endoscopy.Classification.LocalPrincipalBlockRay
import Langlands.Group.GL.ParabolicQuotient
import Langlands.Group.GL.LocalFieldTopology
import Langlands.Endoscopy.SimultaneousTransfer.ContractingJacobianProof
import Langlands.Group.GL.BlockRayProof

/-! # Strict levels and twisted conjugacy in block coordinates -/

open Filter Topology MeasureTheory
open scoped ENNReal NNReal
namespace Langlands.Endoscopy.Classification.PrincipalCuts.Descent
open GeneralLinear HarmonicAnalysis SimultaneousTransfer
universe u g b

variable {G : LocalGroup.{g}} {M : LocalGroup.{b}} {θ : MulAut G.X} {τ : MulAut M.X}
    {P : Descent G θ M τ} {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {n : ℕ} {B : BlockShape n} {ρ : G.X →ₜ* GeneralLinear n F}
    {K : OpenSubgroup G.X} {d : ℕ} (H : P.BlockLevels B ρ K d)

local notation "L" => P.chart.i.toMonoidHom.range
local notation "N" => P.chart.U
local notation "J" => rankPrincipalLevel F n
local notation "O" => Subgroup.comap ρ.toMonoidHom (B.oppositeUnipotentSubgroup F)

private def Moves (B : BlockShape n) (x : GeneralLinear n F) : Prop :=
  (∀ j, ∀ u ∈ J j ⊓ B.unipotentSubgroup F, x * u * x⁻¹ ∈ J (j + 1)) ∧
  (∀ j, ∀ l ∈ J j ⊓ B.oppositeUnipotentSubgroup F, x⁻¹ * l * x ∈ J (j + 1))

namespace BlockLevels
include H

private theorem filtration {t : G.X} (ht : Moves B (ρ t)) :
    Nonempty (Jacquet.StrictIwahoriFiltration K.toSubgroup N L O t θ) := by
  let I := fun j => (J (d + j)).comap ρ.toMonoidHom
  refine ⟨⟨I, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩⟩
  · ext x
    exact (H.initial x).symm
  · intro j x hx
    exact (H.initial x).mpr (rankPrincipalLevel_antitone F n (Nat.le_add_right d j) hx)
  · intro j x hx
    rw [Subgroup.mem_normalizer_iff]
    intro y
    change ρ y ∈ J (d + j) ↔ ρ (x * y * x⁻¹) ∈ J (d + j)
    rw [map_mul, map_mul, map_inv]
    exact (conj_mem_rankPrincipalLevel_iff
      (rankPrincipalLevel_le_integralRange F n d ((H.initial x).mp hx)) (ρ y)).symm
  · intro j x
    exact H.stable (d+j) (Nat.le_add_right _ _) x
  · intro U hU
    rw [H.embedding.isInducing.nhds_eq_comap, map_one, mem_comap] at hU
    obtain ⟨V, hV, hsub⟩ := hU
    obtain ⟨k, _, hk⟩ := exists_pos_rankPrincipalLevel_subset F n hV
    exact ⟨k, fun _ hx => hsub (hk (rankPrincipalLevel_antitone F n (Nat.le_add_left k d) hx))⟩
  · intro j g hg
    obtain ⟨l,m,u,hl,hl',hm,hm',hu,hu',he⟩ := H.factor (d+j) (Nat.le_add_right _ _) g hg
    exact ⟨l, ⟨hl,hl'⟩, m, ⟨hm,(H.levi m).mpr hm'⟩, u, ⟨hu,(H.upper u).mpr hu'⟩, he⟩
  · intro j x hx
    change ρ (t * x * t⁻¹) ∈ J (d + (j + 1))
    rw [map_mul, map_mul, map_inv, ← add_assoc]
    exact ht.1 _ _ ⟨hx.1, (H.upper x).mp hx.2⟩
  · intro j x hx
    change ρ (t⁻¹ * θ.symm x * t) ∈ J (d + (j + 1))
    rw [map_mul, map_mul, map_inv, ← add_assoc]
    apply ht.2
    constructor
    · apply (H.stable (d+j) (Nat.le_add_right _ _) _).mp
      rw [θ.apply_symm_apply]
      exact hx.1
    · apply (H.stable_lower _).mp
      rw [θ.apply_symm_apply]
      exact hx.2

omit [IsNonarchimedeanLocalField F] in
private theorem normalizes : L ≤ Subgroup.normalizer (N : Set G.X) := by
  intro x hx
  rw [Subgroup.mem_normalizer_iff]
  intro y
  rw [H.upper, H.upper, map_mul, map_mul, map_inv]
  exact Subgroup.mem_normalizer_iff.mp
    (B.leviSubgroup_le_normalizer_unipotentSubgroup F ((H.levi x).mp hx)) _

omit [IsNonarchimedeanLocalField F] in
private theorem disjoint_levi : L ⊓ N = ⊥ := by
  refine eq_bot_iff.mpr fun x hx => ?_
  have h : ρ x ∈ B.leviSubgroup F ⊓ B.unipotentSubgroup F :=
    ⟨(H.levi x).mp hx.1, (H.upper x).mp hx.2⟩
  rw [B.leviSubgroup_inf_unipotentSubgroup, Subgroup.mem_bot] at h
  exact Subgroup.mem_bot.mpr (H.embedding.injective (h.trans (map_one ρ).symm))

omit [IsNonarchimedeanLocalField F] in
private theorem disjoint_opposite : O ⊓ (L ⊔ N) = ⊥ := by
  have hsub : L ⊔ N ≤ (B.parabolic F).comap ρ.toMonoidHom :=
    sup_le (fun x hx => B.leviSubgroup_le_parabolic F ((H.levi x).mp hx))
      (fun x hx => B.unipotentSubgroup_le_parabolic F ((H.upper x).mp hx))
  refine eq_bot_iff.mpr fun x hx => Subgroup.mem_bot.mpr (H.embedding.injective ?_)
  rw [map_one]
  obtain ⟨hl, hd⟩ := (B.mem_oppositeUnipotentSubgroup_iff F (ρ x)).mp hx.1
  have hp := (B.mem_parabolic_iff F (ρ x)).mp (hsub hx.2)
  apply Units.ext
  ext a b
  obtain ⟨⟨i,r⟩,rfl⟩ := B.indexEquiv.surjective a
  obtain ⟨⟨j,s⟩,rfl⟩ := B.indexEquiv.surjective b
  change (ρ x) (B.index i r) (B.index j s) = (1 : Matrix (Fin n) (Fin n) F) (B.index i r) (B.index j s)
  by_cases h : i = j
  · subst j
    simp only [hd, Matrix.one_apply, (B.index i).injective.eq_iff]
  have hne : B.index i r ≠ B.index j s := fun e => h (congrArg Sigma.fst (B.indexEquiv.injective e))
  rw [Matrix.one_apply_ne hne]
  rcases lt_or_gt_of_ne h with h | h
  · exact (B.mem_oppositeParabolic_iff F _).mp hl i j r s h
  · exact hp i j r s h

end BlockLevels

private theorem chart_ad (m : M.X) (u : N) :
    (P.chart.adU m u).val = P.chart.i m * θ u.val * (P.chart.i m)⁻¹ := by
  rw [P.chart.restrict, P.inclusion]
  apply ((TwistedSpace.ofAut θ).chart (P.chart.i m)).injective
  change ((TwistedSpace.ofAut θ).chart (P.chart.i m))
      (((TwistedSpace.ofAut θ).chart (P.chart.i m)).symm (P.chart.i m * θ u.val)) =
    P.chart.i m * θ u.val * (P.chart.i m)⁻¹ * P.chart.i m
  rw [Equiv.apply_symm_apply, inv_mul_cancel_right]

private theorem chart_twist (P : Descent G θ M τ) (m : M.X) : P.chart.i (τ m) = θ (P.chart.i m) := by
  have h := P.chart.right 1 m
  change P.chart.j (1 * τ m) = P.chart.j 1 * θ (P.chart.i m) at h
  simpa only [one_mul, P.inclusion, map_one] using h

private def radicalLevel (P : Descent G θ M τ) (K : OpenSubgroup G.X) : OpenSubgroup P.chart.U :=
  OpenSubgroup.comap P.chart.U.subtype continuous_subtype_val K

private theorem compact_radicalLevel (P : Descent G θ M τ) (hK : IsCompact (K : Set G.X)) :
    IsCompact (radicalLevel P K : Set P.chart.U) :=
  P.chart.closed.isClosedEmbedding_subtypeVal.isCompact_preimage hK

private theorem root_on_coset (hK : IsCompact (K : Set G.X)) (z : Subgroup.center M.X)
    {m h : M.X} (hm : m * h⁻¹ ∈ P.level K) :
    P.chart.root (z.val * m) = P.chart.root (z.val * h) := by
  let V := radicalLevel P K
  have he : P.chart.adU (z.val * m) ⁻¹' (V : Set N) =
      P.chart.adU (z.val * h) ⁻¹' (V : Set N) := by
    ext u
    change (P.chart.adU (z.val * m) u).val ∈ K ↔ (P.chart.adU (z.val * h) u).val ∈ K
    have heq : (P.chart.adU (z.val * m) u).val =
        P.chart.i (m * h⁻¹) * (P.chart.adU (z.val * h) u).val * (P.chart.i (m * h⁻¹))⁻¹ := by
      have hz : m * h⁻¹ * (z.val * h) = z.val * m := by
        rw [← mul_assoc, (Subgroup.mem_center_iff.mp z.property (m * h⁻¹)), mul_assoc, inv_mul_cancel_right]
      rw [chart_ad, chart_ad, ← hz, map_mul]
      group
    rw [heq]
    exact (Subgroup.mem_normalizer_iff.mp (Subgroup.le_normalizer
      (show P.chart.i (m * h⁻¹) ∈ K.toSubgroup from hm)) _).symm
  have hV := V.isOpen.measurableSet
  have meas : ∀ y, Measurable (P.chart.adU y) := fun y => (P.chart.adU y).continuous.measurable
  have hmeasure := congrArg P.chart.du he
  rw [← Measure.map_apply (meas _) hV,
      ← Measure.map_apply (meas _) hV,
      P.chart.modulus, P.chart.modulus, Measure.smul_apply, Measure.smul_apply,
      smul_eq_mul, smul_eq_mul] at hmeasure
  have hpos := (V.isOpen.measure_pos P.chart.du ⟨1,V.one_mem⟩).ne'
  have hfin := (compact_radicalLevel P hK).measure_ne_top (μ := P.chart.du)
  have hr := (ENNReal.mul_left_inj hpos hfin).mp hmeasure
  have hr' := inv_injective hr
  rw [← ENNReal.coe_pow, ← ENNReal.coe_pow] at hr'
  exact (pow_left_inj₀ zero_le zero_le (by decide : 2 ≠ 0)).mp (ENNReal.coe_injective hr')

private theorem twisted_norm {s t y : G.X} (hθ : Function.Involutive θ)
    (he : y⁻¹ * s * θ y = t) : s * θ s * y = y * (t * θ t) := by
  rw [← he, map_mul, map_mul, map_inv, hθ y]
  group

private theorem iterate_even (hθ : Function.Involutive θ) (m : M.X) (u : N) (k : ℕ) :
    ((P.chart.adU m)^[2 * k] u).val =
      (P.chart.i m * θ (P.chart.i m)) ^ k * u.val * ((P.chart.i m * θ (P.chart.i m)) ^ k)⁻¹ := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ, Nat.add_comm, Function.iterate_add_apply, Function.iterate_succ_apply',
      Function.iterate_one, chart_ad, chart_ad, map_mul, map_mul, map_inv, hθ, ih, pow_succ']
    simp only [mul_inv_rev, mul_assoc]

private theorem tendsto_iterate_of_even {X : Type*} [TopologicalSpace X] (f : X → X) (p : X)
    (h : ∀ x, Tendsto (fun k : ℕ => f^[2*k] x) atTop (𝓝 p)) (x : X) :
    Tendsto (fun k : ℕ => f^[k] x) atTop (𝓝 p) := by
  refine tendsto_def.mpr fun U hU => ?_
  obtain ⟨a,ha⟩ := eventually_atTop.1 ((h x) hU)
  obtain ⟨b,hb⟩ := eventually_atTop.1 ((h (f x)) hU)
  filter_upwards [eventually_ge_atTop (2*(a+b))] with k hk
  change f^[k] x ∈ U
  rcases show k = 2 * (k/2) ∨ k = 2 * (k/2) + 1 by omega with he|he
  · rw [he]
    exact ha (k/2) (by omega)
  · rw [he, Function.iterate_succ_apply]
    exact hb (k/2) (by omega)

private def Attracts (B : BlockShape n) (x : GeneralLinear n F) : Prop :=
  ∀ u ∈ B.unipotentSubgroup F, Tendsto (fun k : ℕ => x ^ k * u * (x ^ k)⁻¹) atTop (𝓝 1)

private def normImage (P : Descent G θ M τ) (ρ : G.X →ₜ* GeneralLinear n F) (m : M.X) :=
  ρ (P.chart.i m * θ (P.chart.i m))

namespace BlockLevels
include H

omit [IsNonarchimedeanLocalField F] in
private theorem ad_tendsto (hθ : Function.Involutive θ) (m : M.X)
    (hm : Attracts B (normImage P ρ m)) (u : N) :
    Tendsto (fun k : ℕ => (P.chart.adU m)^[k] u) atTop (𝓝 1) := by
  refine tendsto_iterate_of_even (P.chart.adU m) 1 (fun x => ?_) u
  rw [IsEmbedding.subtypeVal.tendsto_nhds_iff, H.embedding.tendsto_nhds_iff]
  change Tendsto (fun k : ℕ => ρ (((P.chart.adU m)^[2 * k] x).val)) atTop (𝓝 (ρ 1))
  simp only [iterate_even hθ, map_mul, map_pow, map_inv, map_one]
  simpa only [normImage, map_mul] using hm (ρ x.val) ((H.upper x.val).mp x.property)

private theorem contracts_jacobian
    (hj : ParabolicChart.ContractingJacobianStatement.{g,g,b,b}) (hK : IsCompact (K : Set G.X))
    (hθ : Function.Involutive θ) (m : M.X) (hm : Moves B (ρ (P.chart.i m)))
    (ha : Attracts B (normImage P ρ m)) :
    P.Contracts m ∧ P.chart.du.IsMulRightInvariant ∧ P.chart.Jacobian m (P.chart.root m ^ 2)⁻¹ := by
  let V := radicalLevel P K
  have hv : ∀ u ∈ V, P.chart.adU m u ∈ V := by
    intro u hu
    change (P.chart.adU m u).val ∈ K
    rw [chart_ad, H.initial, map_mul, map_mul, map_inv]
    apply rankPrincipalLevel_antitone F n (Nat.le_succ d)
    refine hm.1 d _ ⟨(H.stable d le_rfl u.val).mpr ((H.initial _).mp hu), ?_⟩
    exact (H.upper _).mp ((H.stable_upper _).mpr u.property)
  have ht := H.ad_tendsto hθ m ha
  have hc := compact_radicalLevel P hK
  have := LocalFieldTopology.generalLinear_secondCountableTopology F n
  have := H.embedding.secondCountableTopology
  exact ⟨⟨V, hc, hv, fun u => ((ht u).eventually (V.isOpen.eventually_mem V.one_mem)).exists⟩,
    hj P.chart m V hc hv ht⟩

end BlockLevels

private def Rigid (P : Descent G θ M τ) (C : Set M.X) : Prop :=
  ∀ u ∈ C, ∀ v ∈ C, ∀ y : G.X,
    y⁻¹ * P.chart.i u * θ y = P.chart.i v → y ∈ P.chart.i.toMonoidHom.range

private theorem Rigid.conjugate {C : Set M.X} (hC : Rigid P C) (u : M.X) (hu : u ∈ C)
    (v : M.X) (hv : v ∈ C)
    (h : (TwistedSpace.ofAut θ).IsConjugate ⊤ (P.chart.i u) (P.chart.i v)) :
    (TwistedSpace.ofAut τ).IsConjugate ⊤ u v := by
  obtain ⟨y, _, hy⟩ := h
  obtain ⟨m,rfl⟩ := hC u hu v hv y hy
  refine ⟨m, Subgroup.mem_top _, P.chart.inj ?_⟩
  change P.chart.i (m⁻¹ * u * τ m) = P.chart.i v
  rw [map_mul, map_mul, map_inv, chart_twist]
  exact hy

private theorem Rigid.descent {C : Set M.X} (hC : Rigid P C) (z : Subgroup.center M.X)
    {h : M.X} (hcover : ∀ m, m * h⁻¹ ∈ P.level K → z.val * m ∈ C) :
    BaseChange.Unitary.LeviDescent θ.toMonoidHom K.toSubgroup L (P.chart.i (z.val * h)) := by
  intro y t₁ t₂ h₁ h₂ he
  have hmem (t : G.X) (ht : t ∈ K.toSubgroup ⊓ L) :
      ∃ u ∈ C, P.chart.i u = t * P.chart.i (z.val * h) := by
    obtain ⟨m,hm⟩ := ht.2
    change P.chart.i m = t at hm
    refine ⟨z.val * (m*h), hcover _ ?_, ?_⟩
    · rw [mul_inv_cancel_right]
      change P.chart.i m ∈ K
      rw [hm]
      exact ht.1
    · rw [← mul_assoc, ← Subgroup.mem_center_iff.mp z.property m, mul_assoc, map_mul, hm]
  obtain ⟨u,hu,hui⟩ := hmem _ h₁
  obtain ⟨v,hv,hvi⟩ := hmem _ h₂
  exact hC u hu v hv y (by rw [hui,hvi]; exact he)

omit [IsNonarchimedeanLocalField F] [ValuativeRel F] in
private theorem norm_translate (P : Descent G θ M τ) (ρ : G.X →ₜ* GeneralLinear n F)
    (z : Subgroup.center M.X) (hz : θ (P.chart.i z.val) = P.chart.i z.val) (m : M.X) :
    normImage P ρ (z.val * m) = ρ (P.chart.i z.val) ^ 2 * normImage P ρ m := by
  have hc : P.chart.i m * P.chart.i z.val = P.chart.i z.val * P.chart.i m := by
    rw [← map_mul, ← map_mul, Subgroup.mem_center_iff.mp z.property m]
  unfold normImage
  rw [map_mul P.chart.i, map_mul θ, hz, pow_two, ← map_mul ρ, ← map_mul ρ]
  simp only [← mul_assoc]
  rw [mul_assoc (P.chart.i z.val) (P.chart.i m), hc, ← mul_assoc]

private theorem ratio_squared {a : ℕ → Fˣ} {b : ℕ → Fˣ}
    (h : Tendsto (fun k => ((a k * (b k)⁻¹ : Fˣ) : F)) atTop (𝓝 0)) :
    Tendsto (fun k => ((a k ^ 2 * (b k ^ 2)⁻¹ : Fˣ) : F)) atTop (𝓝 0) := by
  simpa only [mul_pow, inv_pow, Units.val_pow_eq_pow_val, zero_pow (by decide : 2 ≠ 0)] using
    (show Tendsto (fun k => (((a k * (b k)⁻¹ : Fˣ) ^ 2 : Fˣ) : F)) atTop (𝓝 (0 ^ 2 : F)) from by
      simpa only [Units.val_pow_eq_pow_val] using h.pow 2)

namespace BlockLevels
include H

set_option maxHeartbeats 800000 in
private theorem eventual (hr : BlockShape.BlockRayStatement.{u}) (hθ : Function.Involutive θ)
    (π : Fˣ) (hπ : Iwasawa.IsUniformizingElement (ValuativeRel.valuation F) π)
    (z : ℕ → Subgroup.center M.X) (a : ℕ → Fin B.length → Fˣ)
    (hz : ∀ k, θ (P.chart.i (z k).val) = P.chart.i (z k).val)
    (hza : ∀ k, ρ (P.chart.i (z k).val) = B.blockScalar F (a k))
    (ha : ∀ i j, i < j → Tendsto (fun k => ((a k i * (a k j)⁻¹ : Fˣ) : F)) atTop (𝓝 0))
    (S : Set M.X) (hS : IsCompact S) :
    ∀ᶠ k in atTop, let C := (fun m => (z k).val * m) '' S
      Rigid P C ∧ ∀ m ∈ C, Moves B (ρ (P.chart.i m)) ∧ Attracts B (normImage P ρ m) := by
  have hlev (m : M.X) : ρ (P.chart.i m) ∈ B.leviSubgroup F := (H.levi _).mp ⟨m,rfl⟩
  have h₁ := hr B π hπ a ha ((fun m => ρ (P.chart.i m)) '' S)
    (hS.image (ρ.continuous.comp P.chart.i.continuous)) (by rintro _ ⟨m,_,rfl⟩; exact hlev m)
  have hn (m : M.X) : normImage P ρ m = ρ (P.chart.i (m * τ m)) := by
    rw [normImage, map_mul P.chart.i, chart_twist]
  have ht : Continuous τ := by
    have ht' := P.chart.levi.continuous_right.comp
      (show Continuous (fun m : M.X => ((1 : M.X),m)) by fun_prop)
    change Continuous (fun m => 1 * τ m) at ht'
    simpa only [one_mul] using ht'
  have hcont : Continuous (normImage P ρ) := by
    rw [show normImage P ρ = _ from funext hn]
    exact ρ.continuous.comp (P.chart.i.continuous.comp (continuous_id.mul ht))
  have h₂ := hr B π hπ (fun k => a k ^ 2) (fun i j hij => ratio_squared
    (a := fun k => a k i) (b := fun k => a k j) (ha i j hij)) (normImage P ρ '' S)
    (hS.image hcont)
    (by rintro _ ⟨m,_,rfl⟩; rw [hn]; exact hlev _)
  filter_upwards [h₁,h₂] with k hk hk'
  let C := (fun m => (z k).val * m) '' S
  have him : ∀ m ∈ C, normImage P ρ m ∈
      (fun x => B.blockScalar F (a k ^ 2) * x) '' (normImage P ρ '' S) := by
    rintro _ ⟨m,hm,rfl⟩
    refine ⟨_,⟨m,hm,rfl⟩,?_⟩
    rw [norm_translate P ρ _ (hz k), hza, map_pow]
  constructor
  · intro u hu v hv y he
    apply (H.levi y).mpr
    apply hk'.1 _ (him u hu) _ (him v hv) (ρ y)
    exact (by simpa only [normImage, map_mul] using congrArg ρ (twisted_norm hθ he))
  · intro m hm
    have hmem : ρ (P.chart.i m) ∈
        (fun x => B.blockScalar F (a k) * x) '' ((fun m => ρ (P.chart.i m)) '' S) := by
      obtain ⟨m,hm,rfl⟩ := hm
      exact ⟨_, ⟨m,hm,rfl⟩, by rw [map_mul, map_mul, hza]⟩
    exact ⟨⟨(hk.2 _ hmem).1, (hk.2 _ hmem).2.1⟩, (hk'.2 _ (him m hm)).2.2⟩

end BlockLevels

/-- The two matrix estimates on the scalar and its square give strict
levels, the Jacobian and descent of conjugacy on the translated cover. -/
theorem blockChamber_of_estimates (hr : BlockShape.BlockRayStatement.{u})
    (hj : ParabolicChart.ContractingJacobianStatement.{g,g,b,b}) : BlockChamberStatement.{u,g,b} := by
  intro F _ _ _ _ G M θ τ P n B ρ K d H hK hθ π hπ z a hz hza ha φ S hS hcover
  filter_upwards [H.eventual hr hθ π hπ z a hz hza ha S hS] with k hk
  let C := (fun m => (z k).val * m) '' S
  obtain ⟨hrigid, hm⟩ := hk
  have hc := fun m (h : m ∈ C) => H.contracts_jacobian hj hK hθ m (hm m h).1 (hm m h).2
  refine ⟨⟨⟨fun m h => (hc m h).1, hrigid.conjugate⟩, ?_⟩, fun m h => (hc m h).2⟩
  intro h hh
  have hcos : ∀ m, m * h⁻¹ ∈ P.level K → (z k).val * m ∈ C :=
    fun m hmh => ⟨m, hcover h hh m hmh, rfl⟩
  have hh' := hcos h (by rw [mul_inv_cancel]; exact (P.level K).one_mem)
  exact ⟨⟨H.normalizes, H.disjoint_levi, H.stable_upper,
    ⟨_, H.disjoint_opposite, H.filtration (hm _ hh').1⟩, hrigid.descent (z k) hcos⟩,
    fun m hmh => ⟨hcos m hmh, root_on_coset hK (z k) hmh⟩⟩

/-- Contracting Levi chambers on compact translates of a fixed block ray. -/
theorem blockChamber : BlockChamberStatement.{u,g,b} :=
  blockChamber_of_estimates BlockShape.blockRay ParabolicChart.contractingJacobian

end Langlands.Endoscopy.Classification.PrincipalCuts.Descent

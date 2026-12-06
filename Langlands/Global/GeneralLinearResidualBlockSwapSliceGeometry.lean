import Langlands.Global.GeneralLinearResidualBlockSwapSectionFiber

/-! # Levi slice coordinates for the ordinary block-swap integral -/

noncomputable section

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open NumberField

namespace Langlands.Global.GeneralLinearResidual

open AdelicBlockParabolic (Full FullLevi)
open Automorphic (CuspidalOperatorRealization)
open CuspidalPairEisenstein CuspidalPairEisenstein.Oneplace
open FiniteAdelicGL (localIntegral)
open PrimitiveAdelicHeight (standardCompact)

universe u

variable {F : Type u} [Field F] [NumberField F] {r t : ℕ} (v : FinitePlace F)

local notation "n" => r + t + 2
local notation "B" => blockShape r t
local notation "embed" => GeneralLinear.BlockShape.leviEmbedding B (Adeles F)
local notation "LL" => localLevi F r t v
local notation "LGL" m:max => FiniteLocalGL F m v

/-- Remove the two components at `v` from an adelic Levi element. -/
def leviAwayAt (m : FullLevi F B) : FullLevi F B :=
  m * (LL (comp F (r + 1) v (leviFst m)) (comp F (t + 1) v (leviSnd m)))⁻¹

private theorem leviAwayAt_fst (m : FullLevi F B) :
    comp F (r + 1) v (leviFst (leviAwayAt v m)) = 1 := by
  change comp F (r + 1) v (leviFst m *
    (adelicAt F (r + 1) v (comp F (r + 1) v (leviFst m)))⁻¹) = 1
  rw [map_mul, map_inv, comp_adelicAt, mul_inv_cancel]

private theorem leviAwayAt_snd (m : FullLevi F B) :
    comp F (t + 1) v (leviSnd (leviAwayAt v m)) = 1 := by
  change comp F (t + 1) v (leviSnd m *
    (adelicAt F (t + 1) v (comp F (t + 1) v (leviSnd m)))⁻¹) = 1
  rw [map_mul, map_inv, comp_adelicAt, mul_inv_cancel]

private theorem localLevi_mul (a₁ b₁ : LGL (r + 1)) (a₂ b₂ : LGL (t + 1)) :
    LL (a₁ * b₁) (a₂ * b₂) = LL a₁ a₂ * LL b₁ b₂ := by
  funext i
  fin_cases i
  · exact adelicAt_mul (r + 1) v a₁ b₁
  · exact adelicAt_mul (t + 1) v a₂ b₂

private theorem localLevi_mem_standardCompact {a : LGL (r + 1)} {b : LGL (t + 1)}
    (ha : a ∈ localIntegral F (r + 1) v) (hb : b ∈ localIntegral F (t + 1) v) :
    embed (LL a b) ∈ standardCompact F n := by
  rw [← blockAt_blockSum]
  apply adelicAt_mem_standardCompact v (reindex_mem_localIntegral v ?_)
  let E := CompletionPadic.padicField v
  have ha' : a ∈ Correspondence.sphericalSubgroup E r :=
    (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v r) a).mp ha
  have hb' : b ∈ Correspondence.sphericalSubgroup E t :=
    (SetLike.ext_iff.mp (FiniteAdelicGL.localIntegral_eq_sphericalSubgroup F v t) b).mp hb
  exact Shahidi.OpenCell.blockSum_mem_integralSubgroup
    (v := @ValuativeRel.valuation _ _ E.canonicalTopologicalData.valuativeRel) ha' hb'

variable [CompactSpace (AdeleQuotient F)]

set_option maxHeartbeats 800000 in
/-- If the argument is integral at `v`, its Levi part at `v` can be absorbed into
its compact factor. Local Levi translation then acts to the right of the resulting
base Levi in the twisted section. -/
theorem exists_twistedLeviSlice_at_integral
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F n → ℂ} (hφ : IsSection T T' φ) (s : ℂ)
    (h : AdelicGL F n) (hh : comp F n v h ∈ localIntegral F n v) :
    ∃ (m : FullLevi F B) (k : AdelicGL F n), k ∈ standardCompact F n ∧
      twisted φ s h = twisted φ s (embed m * k) ∧
      ∀ (g₁ : LGL (r + 1)) (g₂ : LGL (t + 1)),
        twisted φ s (embed (LL g₁ g₂) * h) =
          twisted φ s (embed (m * LL g₁ g₂) * k) := by
  obtain ⟨p, k₀, hk₀, hpk⟩ := exists_parabolic_factor' F r t h
  have hp : comp F n v p.val ∈ localIntegral F n v := by
    have e : p.val = h * k₀⁻¹ := by rw [← hpk, mul_inv_cancel_right]
    rw [e, map_mul, map_inv]
    exact mul_mem hh (inv_mem (comp_mem_localIntegral_of_mem_standardCompact v hk₀))
  let M := (B).leviProjection (Adeles F) p
  let Q := LL (comp F (r + 1) v (leviFst M)) (comp F (t + 1) v (leviSnd M))
  let m := leviAwayAt v M
  let k := embed Q * k₀
  let u := (((B).unipotentPart (Adeles F) p : (B).parabolic (Adeles F)) : AdelicGL F n)
  have hu : u ∈ (B).unipotentSubgroup (Adeles F) := unipotentPart_mem p
  have hk : k ∈ standardCompact F n :=
    mul_mem (localLevi_mem_standardCompact v (comp_leviFst_mem v p hp) (comp_leviSnd_mem v p hp)) hk₀
  have hmk : u * (embed m * k) = h := by
    calc
      _ = (u * embed M) * k₀ := by
        change u * (embed (M * Q⁻¹) * (embed Q * k₀)) = _
        rw [map_mul, map_inv]
        group
      _ = _ := (congrArg (· * k₀) (parabolic_eq_unipotent_mul_levi p).symm).trans hpk
  refine ⟨m, k, hk, (congrArg (twisted φ s) hmk.symm).trans
    (twisted_unipotent_mul hφ s u hu (embed m * k)), ?_⟩
  intro g₁ g₂
  let R := LL g₁ g₂
  have hcomm : Commute m R := by
    change m * R = R * m
    funext i
    fin_cases i
    · exact (commute_adelicAt v (leviAwayAt_fst v M) g₁).eq
    · exact (commute_adelicAt v (leviAwayAt_snd v M) g₂).eq
  have he : embed R * h =
      (embed R * u * (embed R)⁻¹) * (embed (m * R) * k) := by
    rw [← hmk, hcomm.eq, map_mul]
    group
  rw [he, twisted_unipotent_mul hφ s _ (levi_conj_mem R u hu)]

set_option maxHeartbeats 1000000 in
/-- In a local parabolic Iwasawa decomposition, the local unipotent and compact factors
of the cell disappear from the twisted section with a compact source Levi translate. -/
theorem twisted_blockAt_cell_eq_levi
    {T : CuspidalOperatorRealization F r} {T' : CuspidalOperatorRealization F t}
    {φ : AdelicGL F n → ℂ} {S : Finset (FinitePlace F)}
    (hφ : IsSection T T' φ) (hsph : IsSphericalOutside F r t S φ)
    (s : ℂ) (hv : v ∉ S) (h : AdelicGL F n) (hh : comp F n v h = 1)
    {u k : Langlands.GeneralLinear (r + 1 + (t + 1)) (FiniteCompletion F v)}
    (hu : u ∈ (Shahidi.UnramifiedSection.shape r t).unipotentSubgroup (FiniteCompletion F v))
    (hk : k ∈ Shahidi.UnramifiedSection.integralGroup (CompletionPadic.padicField v) r t)
    (b g₁ : LGL (r + 1)) (a g₂ : LGL (t + 1)) :
    twisted φ s (embed (LL b a) * (h * blockAt F r t v
      (u * GeneralLinear.blockSum (g₁, g₂) * k))) =
      twisted φ s (embed (LL (b * g₁) (a * g₂)) * h) := by
  let U := blockAt F r t v u
  let M := blockAt F r t v (GeneralLinear.blockSum (g₁, g₂))
  let C := embed (LL b a)
  have hu' : U ∈ (B).unipotentSubgroup (Adeles F) := blockAt_mem_unipotentSubgroup v hu
  have hU : Commute h U := commute_adelicAt v hh _
  have hM : Commute h M := commute_adelicAt v hh _
  have he : C * (h * blockAt F r t v (u * GeneralLinear.blockSum (g₁, g₂) * k)) =
      (C * U * C⁻¹) * (C * M * h) * blockAt F r t v k := by
    rw [blockAt_mul, blockAt_mul]
    change C * (h * (U * M * blockAt F r t v k)) = _
    rw [← mul_assoc h, ← mul_assoc h, hU.eq, mul_assoc U h, hM.eq]
    group
  change twisted φ s (C * (h * blockAt F r t v _)) = _
  rw [he, twisted_mul_adelicAt_of_spherical hsph s v hv (reindex_mem_localIntegral v hk),
    twisted_unipotent_mul hφ s _ (levi_conj_mem (LL b a) U hu')]
  change twisted φ s ((embed (LL b a) * blockAt F r t v (GeneralLinear.blockSum (g₁, g₂))) * h) = _
  rw [blockAt_blockSum, ← map_mul, ← localLevi_mul]

end Langlands.Global.GeneralLinearResidual

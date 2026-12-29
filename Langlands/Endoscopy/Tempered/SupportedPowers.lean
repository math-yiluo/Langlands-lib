import Langlands.Endoscopy.Tempered.SupportedPowersStatement
import Langlands.Endoscopy.CoTempered.PairedComponents
import Langlands.Endoscopy.CoTempered.PairedScalars

/-! # Recovery from a component average and its bound or square -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet MeasureTheory HarmonicAnalysis BaseChange
open CoTempered.PairedExtension
open scoped Classical
universe u v w i g r o m a

namespace SupportedPowers
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private lemma parity_sq (d : ZMod 2) : parityCharacter d ^ 2 = 1 := by
  rw [sq, ← AddChar.map_add_eq_mul, CharTwo.add_self_eq_zero, AddChar.map_zero_eq_one]

private lemma unit_norm {y : ℂ} (hy : y ^ 2 = 1) : ‖y‖ = 1 := by
  rcases mul_self_eq_one_iff.mp (sq y ▸ hy) with rfl | rfl <;> simp

private lemma rigid {u v b : ℂ} (hb : b ^ 2 = 1) (h : (u + v) / 2 = b)
    (alt : (‖u‖ ≤ 1 ∧ ‖v‖ ≤ 1) ∨ (u ^ 2 + v ^ 2) / 2 = 1) : u = b := by
  have huv : u + v = 2 * b := by linear_combination 2 * h
  have he : u = v := by
    apply sub_eq_zero.mp
    rcases alt with ⟨hu,hv⟩ | h₂
    · have hpar := parallelogram_law_with_norm ℂ u v
      rw [huv, norm_mul, unit_norm hb] at hpar
      norm_num at hpar
      apply norm_eq_zero.mp
      nlinarith [norm_nonneg u, norm_nonneg v]
    · apply eq_zero_of_pow_eq_zero (n := 2)
      linear_combination 4 * h₂ - (u + v + 2 * b) * huv - 4 * hb
  linear_combination h + he / 2

private lemma fibre (ha : (B.P x).sArthur = 0) (k : (B.packet x).Occ) :
    weight B x ((B.packet x).toSupport k) ≠ 0 := by
  let J := Finset.univ.filter fun j => (B.packet x).toSupport j = (B.packet x).toSupport k
  have hJ : J.Nonempty := ⟨k, Finset.mem_filter.mpr ⟨Finset.mem_univ _, rfl⟩⟩
  unfold weight
  rw [← Finset.sum_filter]
  simp only [ha, PacketTable.sign, map_zero, AddChar.map_zero_eq_one, Finset.sum_const,
    nsmul_eq_mul, mul_one]
  exact Nat.cast_ne_zero.mpr (Finset.card_pos.mpr hJ).ne'

variable {t : B.S.DetTwist (B.P x).group} (a : t.PacketAction (B.packet x))

private def partner (c : (B.packet x).Support) : (B.packet x).Support :=
  ⟨t.twist c.val, by
    obtain ⟨j,hj⟩ := c.property
    exact ⟨a.perm j, (a.label j).trans (congrArg t.twist hj)⟩⟩

private lemma onComponent (he : B.C.kind (B.P x).group = .evenO)
    (s : A (B.P x).I) {h : B.S.Test (B.P x).group} (hs : B.S.Support (B.P x) s h) :
    B.S.OnComponent ((B.P x).family.det s) h := by
  intro y hy
  by_cases h0 : (B.P x).family.det s = 0
  · exact (hs he).1 h0 y (fun hmem => hy (by rw [ECR.Spectrum.component, ite_eq_left hmem, h0]))
  · have h1 : (B.P x).family.det s = 1 :=
      (show ∀ d : ZMod 2, d ≠ 0 → d = 1 by decide) _ h0
    apply (hs he).2 h0
    by_contra hmem
    exact hy (by rw [ECR.Spectrum.component, ite_eq_right hmem, h1])

private lemma average (he : B.C.kind (B.P x).group = .evenO)
    (ht : B.S.ComponentTests (B.P x).group) (ha : (B.P x).sArthur = 0)
    (s : A (B.P x).I) (z : (B.packet x).Support → ℂ) (hs : TraceAt B x s z)
    (k : (B.packet x).Occ) (b : ℂ) (hb : ∀ j,
      (B.packet x).toSupport j = (B.packet x).toSupport k → B.sign x j s = b) :
    (z ((B.packet x).toSupport k) + parityCharacter ((B.P x).family.det s) *
      z (partner a ((B.packet x).toSupport k))) / 2 = b := by
  let p := parityCharacter ((B.P x).family.det s)
  let Z := fun c => (z c + p * z (partner a c)) / 2
  have hperm (j) : (B.packet x).toSupport (a.perm j) = partner a ((B.packet x).toSupport j) :=
    Subtype.ext (a.label j)
  have hinv (c) : partner a (partner a c) = c := Subtype.ext (t.involutive c.val)
  have hcov (j) : Z ((B.packet x).toSupport (a.perm j)) = p * Z ((B.packet x).toSupport j) := by
    have hp : p ^ 2 = 1 := parity_sq _
    rw [hperm]
    dsimp only [Z]
    rw [hinv]
    linear_combination -z (partner a ((B.packet x).toSupport j)) * hp / 2
  refine recover s Z (full_character s Z (fun _ => ⟨ht,t,a,hcov⟩) ?_) _ (fibre ha k) b hb
  intro h hh
  have htr : ∀ c, (B.group x).theta (t.twist c) h = p * (B.group x).theta c h :=
    fun c => t.trace c _ h (onComponent he s hh)
  let R := fun j => B.sign x j (B.P x).sArthur *
    (z ((B.packet x).toSupport j) * (B.group x).theta ((B.packet x).label j) h)
  rw [← hs h hh]
  congr 1
  calc
    _ = ∑ j, (R j + R (a.perm j)) / 2 := by
      refine Finset.sum_congr rfl fun j _ => ?_
      dsimp only [Z, R]
      rw [hperm, a.label, htr]
      simp only [ha, PacketTable.sign, map_zero, AddChar.map_zero_eq_one]
      ring
    _ = ∑ j, R j := by
      rw [← Finset.sum_div, Finset.sum_add_distrib, Equiv.sum_comp a.perm R]
      ring

private lemma scalar (s : A (B.P x).I) (ha : (B.P x).sArthur = 0)
    (hc : B.S.ReferenceComponents (B.packet x)) (z : (B.packet x).Support → ℂ)
    (hs : TraceAt B x s z) (h₂ : B.C.kind (B.P x).group = .evenO →
      (∀ c, ‖z c‖ ≤ 1) ∨ TraceAt B x 0 (fun c => z c ^ 2))
    (k : (B.packet x).Occ) (hk : ∀ j, (B.packet x).toSupport j = (B.packet x).toSupport k →
      B.sign x j s = B.sign x k s) : z ((B.packet x).toSupport k) = B.sign x k s := by
  by_cases he : B.C.kind (B.P x).group = .evenO
  swap
  · exact recover s z (full_character s z (fun h => (he h).elim) hs) _ (fibre ha k) _ hk
  obtain ⟨ht, t, ⟨a⟩⟩ := hc he
  have hb : B.sign x k s ^ 2 = 1 := by
    unfold PacketTable.sign
    rw [sq, ← AddChar.map_add_eq_mul, ← map_add,
      show s + s = 0 from funext fun j => CharTwo.add_self_eq_zero (s j),
      map_zero, AddChar.map_zero_eq_one]
  apply rigid hb (average a he ht ha s z hs k _ hk)
  rcases h₂ he with hnorm | hsq
  · left
    refine ⟨hnorm _, ?_⟩
    rw [norm_mul, unit_norm (parity_sq _), one_mul]
    exact hnorm _
  · right
    rw [mul_pow, parity_sq, one_mul]
    have h0 (j : (B.packet x).Occ) : B.sign x j 0 = 1 := by
      rw [PacketTable.sign, map_zero, AddChar.map_zero_eq_one]
    simpa only [map_zero, AddChar.map_zero_eq_one, one_mul] using
      average a he ht ha 0 _ hsq k 1 (fun j _ => h0 j)

variable {M : Type m} [Group M] [TopologicalSpace M] [IsTopologicalGroup M]
    [T2Space M] [LocallyCompactSpace M] [TotallyDisconnectedSpace M]
    [MeasurableSpace M] [BorelSpace M] {μ : Measure M} [μ.IsHaarMeasure] {θ : M ≃* M}
    {V : (B.packet x).Support → Type a} [∀ c, AddCommGroup (V c)] [∀ c, Module ℂ (V c)]
    {π : ∀ c, Representation ℂ M (V c)} {hd : ∀ c, IsAdmissible (π c)}
    {E F : ∀ c, Extension θ (π c)}

private lemma readTest {z : (B.packet x).Support → ℂ}
    (hz : ∀ c, (E c).toLinearMap = z c • (F c).toLinearMap)
    {s : A (B.P x).I} {n : ℕ} (h : Test B x μ π hd E F s n) :
    TraceAt B x s (fun c => z c ^ n) := by
  obtain ⟨f,b,hb,ht⟩ := h
  intro g hg
  obtain ⟨hF, hE⟩ := ht g hg
  apply mul_left_cancel₀ hb
  rw [← hE, mul_left_comm b, Finset.mul_sum]
  congr 1
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [hz, smul_pow, twistedDistribution_smul, LinearMap.smul_apply, smul_eq_mul, hF]
  change b * (_ * (_ * (B.group x).theta ((B.packet x).label j) g)) =
    _ * (_ * (b * (B.group x).theta ((B.packet x).label j) g))
  ring

private lemma bound {N : Type m} [Group N] {Y : Type a} [AddCommGroup Y] [Module ℂ Y]
    {ρ : Representation ℂ N Y} (hir : ρ.IsIrreducible) {φ : N ≃* N} {A D : Extension φ ρ} {z : ℂ}
    (hz : A.toLinearMap = z • D.toLinearMap) {n : ℕ} (hn : 0 < n)
    (he : A.toLinearMap ^ n = D.toLinearMap ^ n) : ‖z‖ ≤ 1 := by
  have := CharacterSeparation.nontrivial_of_isIrreducible hir
  obtain ⟨v,hv⟩ := exists_ne (0 : Y)
  have hd : (D.toLinearMap ^ n) v ≠ 0 := by
    rw [← map_zero (D.toLinearMap ^ n), Module.End.pow_apply, Module.End.pow_apply]
    exact (Function.Injective.iterate D.injective n).ne hv
  have h1 : z ^ n = 1 := by
    apply smul_left_injective ℂ hd
    rw [hz, smul_pow] at he
    exact (DFunLike.congr_fun he v).trans (one_smul ℂ _).symm
  apply le_of_pow_le_pow_left₀ hn.ne' zero_le_one
  rw [← norm_pow, h1, norm_one, one_pow]

end SupportedPowers
open SupportedPowers

theorem supportedPowers : SupportedPowersStatement.{u,v,w,i,g,r,o,m,a} := by
  intro W _ _ K B x s ha hc
  refine ⟨scalar s ha hc, ?_⟩
  intro M _ _ _ _ _ _ _ _ μ _ V _ _ π hd hir θ E F h₁ h₂ k hk
  have hs (c) : ∃ z : ℂ, (E c).toLinearMap = z • (F c).toLinearMap := by
    obtain ⟨z, hz, _⟩ := admissibleSchur_scalarEndomorphism (π c) (hd c) (hir c)
      ((F c).symm.toIntertwiningMap.comp (E c).toIntertwiningMap)
    refine ⟨z, LinearMap.ext fun v => ?_⟩
    have h := congrArg (fun T : (π c).IntertwiningMap (π c) => T v) hz
    change (F c).symm (E c v) = z • v at h
    change E c v = z • F c v
    exact ((F c).apply_symm_apply _).symm.trans
      ((congrArg (F c) h).trans (map_smul (F c).toLinearEquiv z v))
  choose z hz using hs
  have htrace : TraceAt B x s z := by simpa only [pow_one] using readTest hz h₁
  have alt : B.C.kind (B.P x).group = .evenO →
      (∀ c, ‖z c‖ ≤ 1) ∨ TraceAt B x 0 (fun c => z c ^ 2) := by
    intro he
    rcases h₂ he with hpow | hsq
    · left
      intro c
      obtain ⟨n,hn,h⟩ := hpow c
      exact bound (hir c) (hz c) hn h
    · exact .inr (readTest hz hsq)
  rw [hz, scalar s ha hc z htrace alt k hk]

end Langlands.Endoscopy.Tempered

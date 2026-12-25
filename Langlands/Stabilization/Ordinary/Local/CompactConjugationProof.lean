import Langlands.Stabilization.Ordinary.Local.CompactConjugation

/-! # Smooth conjugation and finite averaging on tests -/

open Filter Topology Langlands.Global Langlands.Endoscopy.Global Langlands.Stabilization.Geometric
open scoped CategoryTheory.MonObj

set_option autoImplicit false
universe u

namespace Langlands.Stabilization.Ordinary.Local

attribute [local instance] Component.pointTopology

section Conjugation

variable {F : Type} [Field F] [NumberField F] {v : FinitePlace F}
  {H : LocalTestData (Sum.inr v : Place F)} {i : H.I} [IsTopologicalGroup (H.C i).points]

local notation "T" => conjugateTest (H := H) i

private theorem conj_one (f : H.componentTests i) : T 1 f = f := by
  apply Subtype.ext
  funext x
  change f.val ((1 : (H.C i).points)⁻¹ * x * 1) = f.val x
  rw [inv_one, one_mul, mul_one]

private theorem conj_mul (f : H.componentTests i) (y z : (H.C i).points) :
    T y (T z f) = T (y * z) f := by
  apply Subtype.ext
  funext x
  change f.val (z⁻¹ * (y⁻¹ * x * y) * z) = f.val ((y * z)⁻¹ * x * (y * z))
  simp only [mul_inv_rev, mul_assoc]

private theorem fixed_support (f : H.componentTests i) :
    ∀ᶠ y in 𝓝 (1 : (H.C i).points), ∀ x, f.val x ≠ 0 → (T y f).val x = f.val x := by
  obtain ⟨hlc, _, K, hK, hsup⟩ := f.property
  have hunif : ∀ᶠ y in 𝓝 (1 : (H.C i).points), ∀ x ∈ K, (T y f).val x = f.val x := by
    apply hK.eventually_forall_of_forall_eventually
    intro x _
    have h : IsLocallyConstant f.val := hlc
    have hc : Continuous (fun z : (H.C i).points × (H.C i).points => z.1⁻¹ * z.2 * z.1) :=
      (continuous_fst.inv.mul continuous_snd).mul continuous_fst
    have h1 := (h.comp_continuous hc).eventually_eq (1, x)
    have h2 := (h.comp_continuous (continuous_snd (X := (H.C i).points))).eventually_eq (1, x)
    filter_upwards [h1, h2] with z hz hz'
    change f.val (z.1⁻¹ * z.2 * z.1) = f.val ((1 : (H.C i).points)⁻¹ * x * 1) at hz
    rw [inv_one, one_mul, mul_one] at hz
    exact hz.trans hz'.symm
  filter_upwards [hunif] with y hy x hx
  obtain ⟨z, hz⟩ := hsup x hx
  have he := hy _ hz
  rw [(T y f).property.2.1, f.property.2.1] at he
  exact mul_left_cancel₀ (Units.ne_zero _) he

private theorem conj_smooth (f : H.componentTests i) : IsLocallyConstant (fun y => T y f) := by
  have h := fixed_support f
  have h1 : ∀ᶠ y in 𝓝 (1 : (H.C i).points), T y f = f := by
    have hinv : Tendsto (fun y : (H.C i).points => y⁻¹) (𝓝 1) (𝓝 1) := by
      have ht := continuous_inv.tendsto (1 : (H.C i).points)
      rwa [inv_one] at ht
    filter_upwards [h, hinv.eventually h] with y hy hy'
    apply Subtype.ext
    funext x
    by_cases hx : f.val x ≠ 0
    · exact hy x hx
    by_cases hz : (T y f).val x ≠ 0
    · have he := hy' (y⁻¹ * x * y) hz
      change f.val ((y⁻¹)⁻¹ * (y⁻¹ * x * y) * y⁻¹) = f.val (y⁻¹ * x * y) at he
      simp only [inv_inv, mul_assoc, mul_inv_cancel, mul_one, mul_inv_cancel_left] at he
      change f.val (y⁻¹ * x * y) = f.val x
      rw [mul_assoc, he]
    exact (not_not.mp hz).trans (not_not.mp hx).symm
  apply (IsLocallyConstant.iff_eventually_eq _).mpr
  intro y
  have ht : Tendsto (fun z => y⁻¹ * z) (𝓝 y) (𝓝 1) := by
    have hc : Continuous (fun z : (H.C i).points => y⁻¹ * z) := continuous_const.mul continuous_id
    have ht := hc.tendsto y
    rwa [inv_mul_cancel] at ht
  filter_upwards [ht.eventually h1] with z hz
  have he := congrArg (T y) hz
  rw [conj_mul, mul_inv_cancel_left] at he
  exact he

private theorem average_fixed (f : H.componentTests i) (K : Subgroup (H.C i).points)
    (S : Finset (H.componentTests i))
    (hS : ∀ b, b ∈ S ↔ ∃ k : K, T k.val f = b) (y) (hy : y ∈ K) :
    T y (∑ b ∈ S, b) = ∑ b ∈ S, b := by
  have closes (z) (hz : z ∈ K) (b) (hb : b ∈ S) : T z b ∈ S := by
    obtain ⟨k, rfl⟩ := (hS _).mp hb
    exact (hS _).mpr ⟨⟨z * k.val, K.mul_mem hz k.property⟩, (conj_mul f z k.val).symm⟩
  rw [map_sum]
  apply Finset.sum_bij (fun b _ => T y b) (closes y hy)
  · intro a _ b _ hab
    have he := congrArg (T y⁻¹) hab
    rwa [conj_mul, conj_mul, inv_mul_cancel, conj_one, conj_one] at he
  · intro b hb
    exact ⟨T y⁻¹ b, closes y⁻¹ (K.inv_mem hy) _ hb, by rw [conj_mul, mul_inv_cancel, conj_one]⟩
  · exact fun _ _ => rfl

end Conjugation

/-- Take the uniform average over the finite set of distinct translates. -/
theorem compactConjugation : CompactConjugationStatement.{u} := by
  classical
  intro F _ _ v H i _ T f
  have hs := conj_smooth f
  refine ⟨conj_one f, conj_mul f, hs, fun K hK => ?_⟩
  let : CompactSpace K := isCompact_iff_compactSpace.mp hK
  have hfin := (hs.comp_continuous (continuous_subtype_val (p := fun x => x ∈ K))).range_finite
  let S := hfin.toFinset
  have hS (b) : b ∈ S ↔ ∃ k : K, T k.val f = b := hfin.mem_toFinset
  have hcard : (S.card : ℂ) ≠ 0 := by
    have hp : 0 < S.card := Finset.card_pos.mpr ⟨f, (hS f).mpr ⟨1, conj_one f⟩⟩
    exact_mod_cast hp.ne'
  refine ⟨hfin, (S.card : ℂ)⁻¹ • ∑ b ∈ S, b, ?_, ?_, ?_⟩
  · intro k hk
    rw [map_smul, average_fixed f K S hS k hk]
  · intro x hx
    let e : H.componentTests i →ₗ[ℂ] ℂ := (LinearMap.proj x).comp (H.componentTests i).subtype
    change e ((S.card : ℂ)⁻¹ • ∑ b ∈ S, b) = 0
    rw [map_smul, map_sum, Finset.sum_eq_zero, smul_zero]
    intro b hb
    obtain ⟨k, rfl⟩ := (hS b).mp hb
    exact hx _ k.property
  · intro V _ _ q hq
    have he : ∑ b ∈ S, q b = ∑ _b ∈ S, q f := by
      apply Finset.sum_congr rfl
      intro b hb
      obtain ⟨k, rfl⟩ := (hS b).mp hb
      exact hq _ k.property
    rw [map_smul, map_sum, he, Finset.sum_const, ← Nat.cast_smul_eq_nsmul ℂ,
      inv_smul_smul₀ hcard]

end Langlands.Stabilization.Ordinary.Local

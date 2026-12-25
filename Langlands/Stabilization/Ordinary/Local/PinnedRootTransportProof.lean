import Langlands.Stabilization.Ordinary.Local.PinnedRootTransport
import Mathlib.Tactic.Group
import Mathlib.Tactic.Choose

/-! # The two sign comparisons for transported rank-one homomorphisms -/

open Langlands.Endoscopy.Parameter

namespace Langlands.Stabilization.Ordinary.Local

universe u v w

private theorem compareProducts {H Ω : Type*} [Group H] [Group Ω] (T : Subgroup H)
    (ht : ∀ a ∈ T, ∀ b ∈ T, Commute a b) (n : Ω → H)
    (hn : ∀ g h, ∃ t ∈ T, t ^ 2 = 1 ∧ n g * n h = t * n (g * h))
    {g x y j : Ω} (e : g * x = y * j) :
    ∃ t ∈ T, t ^ 2 = 1 ∧ n g * n x = t * (n y * n j) := by
  obtain ⟨a, ha, ha2, ea⟩ := hn g x
  obtain ⟨b, hb, hb2, eb⟩ := hn y j
  refine ⟨a * b⁻¹, T.mul_mem ha (T.inv_mem hb), ?_, ?_⟩
  · rw [(ht _ ha _ (T.inv_mem hb)).mul_pow, inv_pow, ha2, hb2, inv_one, mul_one]
  · rw [ea, e, eb]
    group

private theorem signOfTransport {H : Type*} [Group H] {T : Subgroup H}
    (f f' : SL₂ →* H) (n m : H) (u t : T)
    (hu : u.val ^ 2 = 1)
    (hn : ∀ k, n * f k * n⁻¹ = u.val * f' k * u.val⁻¹)
    (hm : ∀ k, m * f k * m⁻¹ = f' k) (ht : t.val = m * n⁻¹)
    (χ : T →* ℂˣ)
    (hc : ∀ x : T, (∀ k, x.val * f' k * x.val⁻¹ = f' k) → χ x = 1) :
    χ t ^ 2 = 1 := by
  have h : χ (t * u) = 1 := by
    apply hc
    intro k
    rw [Subgroup.coe_mul, ht]
    calc
      _ = m * n⁻¹ * (u.val * f' k * u.val⁻¹) * n * m⁻¹ := by group
      _ = m * f k * m⁻¹ := by rw [← hn]; group
      _ = f' k := hm k
  have hu' : u ^ 2 = 1 := Subtype.ext hu
  have h2 := congrArg (fun z : ℂˣ => z ^ 2) h
  simpa only [map_mul, mul_pow, ← map_pow χ u, hu', map_one, mul_one, one_pow] using h2

theorem pinnedRootTransport : PinnedRootTransportStatement.{u,v,w} := by
  intro H _ T ht Ω _ A _ D r n s f hcover hr hn hs hsimple
  choose b hb x hx using hcover
  let F (a : A) : SL₂ →* H :=
    (MulAut.conj (n (x a))).toMonoidHom.comp (f (b a))
  have hF (a : A) (k : SL₂) : F a k = n (x a) * f (b a) k * (n (x a))⁻¹ := rfl
  have htransport (g : Ω) (a : A) :
      ∃ t ∈ T, t ^ 2 = 1 ∧
        ∀ k, n g * F a k * (n g)⁻¹ = t * F (g • a) k * t⁻¹ := by
    let y := x (g • a)
    let j := y⁻¹ * (g * x a)
    have ej : g * x a = y * j := (mul_inv_cancel_left _ _).symm
    have hj : j • b a = b (g • a) := by
      rw [show j = y⁻¹ * (g * x a) from rfl, mul_smul, inv_smul_eq_iff,
        mul_smul, hx]
      exact (hx _).symm
    have hjD : j • b a ∈ D := hj.symm ▸ hb (g • a)
    obtain ⟨t, hmem, hsq, e⟩ := compareProducts T ht n hn ej
    refine ⟨t, hmem, hsq, fun k => ?_⟩
    have he := hsimple j _ (hb a) hjD k
    rw [hj] at he
    rw [hF, hF]
    calc
      _ = (n g * n (x a)) * f (b a) k * (n g * n (x a))⁻¹ := by group
      _ = t * (n y * (n j * f (b a) k * (n j)⁻¹) * (n y)⁻¹) * t⁻¹ := by
        rw [e]
        group
      _ = _ := by rw [he]
  refine ⟨F, ?_, fun a => ⟨b a, hb a, x a, hx a, hF a⟩, htransport, ?_, ?_⟩
  · intro a ha
    have ha' : x a • b a ∈ D := (hx a).symm ▸ ha
    apply MonoidHom.ext
    intro k
    rw [hF, hsimple _ _ (hb a) ha', hx]
  · intro a
    have e : x a * r (b a) = r a * x a := by
      rw [← hr, hx]
    obtain ⟨t, hmem, hsq, en⟩ := compareProducts T ht n hn e
    have eq : F a s * (n (r a))⁻¹ = t := by
      rw [hF, hs _ (hb a), en]
      group
    rw [eq]
    exact ⟨hmem, hsq⟩
  · intro g a m hm t et χ hc
    obtain ⟨u, hu, hu2, he⟩ := htransport g a
    exact signOfTransport (F a) (F (g • a)) (n g) m ⟨u, hu⟩ t hu2 he hm et χ hc

end Langlands.Stabilization.Ordinary.Local

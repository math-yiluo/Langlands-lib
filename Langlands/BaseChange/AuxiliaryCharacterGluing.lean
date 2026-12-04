import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality
import Mathlib.Algebra.Group.Subgroup.Basic

/-!
# Gluing characters and expanding coset indicators

Two group-theoretic tools for constructing the inducing characters of Henniart–Herb,
Appendix A.1 (printed pp. 185–186):

* `exists_char_of_mul`: if a subgroup `J` of a group is the product `B N` of subgroups, where
  `B` normalizes `N`, a character `θ` of `B` and a `B`-invariant character `χ` of `N` that agree
  on `B ∩ N` glue to a character `Λ` of `J` with `Λ(b n) = θ(b) χ(n)`.
* `indicator_eq_average`: in a finite commutative group `Q`, the indicator of a point `q₀` is
  `|Q|⁻¹ ∑_ψ ψ(q₀)⁻¹ ψ(q)`, the sum running over the complex characters of `Q`.
-/

noncomputable section

namespace Langlands.BaseChange.CharacterGluing

universe u v

section Gluing

variable {G : Type u} [Group G] {M : Type v} [CommGroup M]

/-- **Gluing characters along a product decomposition.** -/
theorem exists_char_of_mul (J B N : Subgroup G) (hB : B ≤ J) (hN : N ≤ J)
    (hdec : ∀ j ∈ J, ∃ b ∈ B, ∃ n ∈ N, j = b * n)
    (hnorm : ∀ b ∈ B, ∀ n ∈ N, b⁻¹ * n * b ∈ N)
    (θ : B →* M) (χ : N →* M)
    (hcompat : ∀ (x : G) (hxB : x ∈ B) (hxN : x ∈ N), θ ⟨x, hxB⟩ = χ ⟨x, hxN⟩)
    (hinv : ∀ (b : G) (hb : b ∈ B) (n : G) (hn : n ∈ N),
      χ ⟨b⁻¹ * n * b, hnorm b hb n hn⟩ = χ ⟨n, hn⟩) :
    ∃ Λ : J →* M, ∀ (b : G) (hb : b ∈ B) (n : G) (hn : n ∈ N),
      Λ ⟨b * n, J.mul_mem (hB hb) (hN hn)⟩ = θ ⟨b, hb⟩ * χ ⟨n, hn⟩ := by
  classical
  -- well-definedness of the glued value
  have hwd : ∀ (b : G) (hb : b ∈ B) (n : G) (hn : n ∈ N) (b' : G) (hb' : b' ∈ B) (n' : G)
      (hn' : n' ∈ N), b * n = b' * n' → θ ⟨b, hb⟩ * χ ⟨n, hn⟩ = θ ⟨b', hb'⟩ * χ ⟨n', hn'⟩ := by
    intro b hb n hn b' hb' n' hn' h
    have hx : b'⁻¹ * b = n' * n⁻¹ := by
      calc b'⁻¹ * b = b'⁻¹ * (b * n) * n⁻¹ := by group
        _ = b'⁻¹ * (b' * n') * n⁻¹ := by rw [h]
        _ = n' * n⁻¹ := by group
    have hxB : b'⁻¹ * b ∈ B := B.mul_mem (B.inv_mem hb') hb
    have hxN : b'⁻¹ * b ∈ N := hx ▸ N.mul_mem hn' (N.inv_mem hn)
    have h1 : θ ⟨b, hb⟩ = θ ⟨b', hb'⟩ * θ ⟨b'⁻¹ * b, hxB⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (by simp)
    have h2 : χ ⟨n', hn'⟩ = χ ⟨b'⁻¹ * b, hxN⟩ * χ ⟨n, hn⟩ := by
      rw [← map_mul]
      congr 1
      exact Subtype.ext (by simp [hx])
    rw [h1, h2, hcompat _ hxB hxN, mul_assoc]
  choose bf hbf nf hnf hdecf using hdec
  let f : J → M := fun j => θ ⟨bf j j.2, hbf j j.2⟩ * χ ⟨nf j j.2, hnf j j.2⟩
  have hf : ∀ (b : G) (hb : b ∈ B) (n : G) (hn : n ∈ N),
      f ⟨b * n, J.mul_mem (hB hb) (hN hn)⟩ = θ ⟨b, hb⟩ * χ ⟨n, hn⟩ := by
    intro b hb n hn
    exact hwd _ _ _ _ _ _ _ _ (hdecf (b * n) (J.mul_mem (hB hb) (hN hn))).symm
  have hfmul : ∀ x y : J, f (x * y) = f x * f y := by
    intro x y
    obtain ⟨x, hx⟩ := x
    obtain ⟨y, hy⟩ := y
    set b₁ := bf x hx
    set n₁ := nf x hx
    set b₂ := bf y hy
    set n₂ := nf y hy
    have hx' : x = b₁ * n₁ := hdecf x hx
    have hy' : y = b₂ * n₂ := hdecf y hy
    have hb₁ := hbf x hx
    have hn₁ := hnf x hx
    have hb₂ := hbf y hy
    have hn₂ := hnf y hy
    have hc : b₂⁻¹ * n₁ * b₂ ∈ N := hnorm b₂ hb₂ n₁ hn₁
    have hprod : x * y = (b₁ * b₂) * ((b₂⁻¹ * n₁ * b₂) * n₂) := by
      rw [hx', hy']
      group
    have hval : f (⟨x, hx⟩ * ⟨y, hy⟩) = θ ⟨b₁ * b₂, B.mul_mem hb₁ hb₂⟩ *
        χ ⟨(b₂⁻¹ * n₁ * b₂) * n₂, N.mul_mem hc hn₂⟩ := by
      have := hf (b₁ * b₂) (B.mul_mem hb₁ hb₂) ((b₂⁻¹ * n₁ * b₂) * n₂) (N.mul_mem hc hn₂)
      rw [← this]
      congr 1
      exact Subtype.ext hprod
    rw [hval]
    have e1 : θ ⟨b₁ * b₂, B.mul_mem hb₁ hb₂⟩ = θ ⟨b₁, hb₁⟩ * θ ⟨b₂, hb₂⟩ := by
      rw [← map_mul]; rfl
    have e2 : χ ⟨(b₂⁻¹ * n₁ * b₂) * n₂, N.mul_mem hc hn₂⟩ =
        χ ⟨b₂⁻¹ * n₁ * b₂, hc⟩ * χ ⟨n₂, hn₂⟩ := by
      rw [← map_mul]; rfl
    rw [e1, e2, hinv b₂ hb₂ n₁ hn₁]
    change _ = (θ ⟨b₁, hb₁⟩ * χ ⟨n₁, hn₁⟩) * (θ ⟨b₂, hb₂⟩ * χ ⟨n₂, hn₂⟩)
    ac_rfl
  refine ⟨{ toFun := f, map_one' := ?_, map_mul' := hfmul }, hf⟩
  have := hf 1 B.one_mem 1 N.one_mem
  have h1 : (⟨(1 : G) * 1, J.mul_mem (hB B.one_mem) (hN N.one_mem)⟩ : J) = 1 :=
    Subtype.ext (mul_one 1)
  rw [h1] at this
  rw [this]
  have hθ : θ ⟨1, B.one_mem⟩ = 1 := map_one θ
  have hχ : χ ⟨1, N.one_mem⟩ = 1 := map_one χ
  rw [hθ, hχ, mul_one]

end Gluing

section Orthogonality

variable {Q : Type u} [CommGroup Q] [Fintype Q] [DecidableEq Q]

/-- **Expansion of a point indicator** in a finite commutative group by complex characters. -/
theorem indicator_eq_average (q₀ q : Q) :
    (if q = q₀ then (1 : ℂ) else 0) =
      (Fintype.card Q : ℂ)⁻¹ *
        ∑ ψ : AddChar (Additive Q) ℂ, ψ (Additive.ofMul (q₀⁻¹ * q)) := by
  rw [AddChar.sum_apply_eq_ite]
  have hcard : (Fintype.card (Additive Q) : ℂ) = Fintype.card Q := by
    exact_mod_cast (Fintype.card_congr (Additive.ofMul : Q ≃ Additive Q)).symm
  have hiff : Additive.ofMul (q₀⁻¹ * q) = 0 ↔ q = q₀ := by
    rw [ofMul_eq_zero, inv_mul_eq_one, eq_comm]
  have hQ : (Fintype.card Q : ℂ) ≠ 0 := Nat.cast_ne_zero.2 Fintype.card_ne_zero
  by_cases h : q = q₀
  · have h2 := hiff.2 h
    rw [ite_eq_left h2, ite_eq_left h, hcard, inv_mul_cancel₀ hQ]
  · rw [ite_eq_right ((not_congr hiff).2 h), ite_eq_right h, mul_zero]

/-- A complex character of `Additive Q` as a homomorphism `Q →* ℂˣ`. -/
def toUnitsHom (ψ : AddChar (Additive Q) ℂ) : Q →* ℂˣ :=
  (ψ.toMonoidHom.comp (MonoidHom.id Q)).toHomUnits

omit [Fintype Q] [DecidableEq Q] in
theorem toUnitsHom_apply (ψ : AddChar (Additive Q) ℂ) (q : Q) :
    ((toUnitsHom ψ q : ℂˣ) : ℂ) = ψ (Additive.ofMul q) :=
  rfl

end Orthogonality

end Langlands.BaseChange.CharacterGluing

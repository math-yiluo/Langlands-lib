import Langlands.Covering.BrylinskiDeligne.MatsumotoExtension.Bruhat

/-!
# Tits's lemma for the section of the Weyl group

If a Weyl element `σ` sends a simple root `β` to a simple root `α`, conjugation by Tits's
section `n(σ)` sends `x_β(v)` to `x_α(v)` and `x_{-β}(v)` to `x_{-α}(v)` (`nsec_conj_of_eq`);
the statement for `x_β` is the root-group part of Matsumoto's Lemma 7.2(b) (printed p. 45). If
`σ β = -α`, it sends `x_β(v)` to `x_{-α}(-v)` and `x_{-β}(v)` to `x_α(-v)`
(`nsec_conj_of_eq_opp`, by writing `σ = (σ s_β) s_β`). The proof of the first statement compares `n(σ) n_β = n(σ s_β) = n(s_α σ) = n_α n(σ)` with the
conjugated factorization `n_β = x_β(1) x_{-β}(-1) x_β(1)` inside the rank-one subgroup of `α`,
which is a faithful image of `SL₂` when the coroots span the cocharacter lattice.
-/

noncomputable section

namespace Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

open Langlands.GroupScheme.SplitExistence Langlands.Group RootPairing Matrix

universe u

variable {J X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum J X Y} {b : P.Base}
  (D : ChevalleyData P b) (K : Type u) [Field K]

section SL2

variable {K}

theorem coe_sl2_upper_lower_upper (a c : K) :
    ((sl2Upper a * sl2Lower c * sl2Upper a : SpecialLinearGroup (Fin 2) K) :
      Matrix (Fin 2) (Fin 2) K) = !![1 + a * c, a * (2 + a * c); c, 1 + a * c] := by
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Upper, sl2Lower, Matrix.mul_apply, Fin.sum_univ_two] <;> ring

theorem sl2Weyl_mul_upper' (v : K) :
    (sl2Weyl : SpecialLinearGroup (Fin 2) K) * sl2Upper v = sl2Lower (-v) * sl2Weyl := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Upper, sl2Lower, sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]

theorem sl2Weyl_mul_lower (v : K) :
    (sl2Weyl : SpecialLinearGroup (Fin 2) K) * sl2Lower v = sl2Upper (-v) * sl2Weyl := by
  apply Subtype.ext
  simp only [Matrix.SpecialLinearGroup.coe_mul]
  ext i j
  fin_cases i <;> fin_cases j <;>
    simp [sl2Upper, sl2Lower, sl2Weyl, Matrix.mul_apply, Fin.sum_univ_two]

end SL2

section Tits

variable [Finite J] [P.IsReduced] (hspan : P.corootSpan ℤ = ⊤)

omit [Finite J] [P.IsReduced] in
include hspan in
/-- A coroot character of a simple root is trivial only at `1`. -/
theorem corootChar_eq_one_self (a : b.support) {t : Kˣ}
    (h : ChevalleyData.corootChar (P := P) (a : J) t = 1) : t = 1 := by
  classical
  let ω := Langlands.RootDatum.fundamentalWeightBasis P b hspan a
  have h1 := congrArg (fun χ : Multiplicative X →* Kˣ => χ (Multiplicative.ofAdd ω)) h
  simp only [ChevalleyData.corootChar, MonoidHom.coe_mk, OneHom.coe_mk, toAdd_ofAdd,
    MonoidHom.one_apply] at h1
  have ha : P.toLinearMap ω (P.coroot a) = 1 := by
    simp [ω, Langlands.RootDatum.fundamentalWeightBasis_pairing]
  rw [ha, zpow_one] at h1
  exact h1

omit [Finite J] [P.IsReduced] in
include hspan in
theorem corootChar_injective (a : b.support) :
    Function.Injective (ChevalleyData.corootChar (P := P) (K := K) (a : J)) := by
  intro s t h
  have h' : ChevalleyData.corootChar (P := P) (a : J) (s * t⁻¹) = 1 := by
    apply MonoidHom.ext
    intro x
    have := congrArg (fun χ : Multiplicative X →* Kˣ => χ x) h
    simp only [ChevalleyData.corootChar, MonoidHom.coe_mk, OneHom.coe_mk,
      MonoidHom.one_apply] at this ⊢
    rw [mul_zpow, _root_.inv_zpow, this, mul_inv_cancel]
  have := corootChar_eq_one_self K hspan a h'
  rwa [mul_inv_eq_one] at this

theorem opp_ne_self (b : P.Base) (j : J) : P.reflectionPerm j j ≠ j := by
  intro h
  have := isPos_reflectionPerm_self_iff b j
  rw [h] at this
  tauto

omit [Finite J] [P.IsReduced] in
theorem opp_opp (j : J) :
    P.reflectionPerm (P.reflectionPerm j j) (P.reflectionPerm j j) = j :=
  P.root.injective (by
    rw [root_reflectionPerm, reflection_apply_self, root_reflectionPerm, reflection_apply_self,
      neg_neg])

omit [Finite J] [P.IsReduced] in
theorem wsimple_mul_self (i : b.support) : wsimple b i * wsimple b i = 1 := by
  apply Subtype.ext
  change simplePerm b i * simplePerm b i = 1
  ext j
  simp [simplePerm, Equiv.Perm.mul_apply]

theorem x_eq_one_iff {j : J} {s : K} : D.x j s = 1 ↔ s = 0 := by
  constructor
  · intro h
    by_contra hs
    have h' : D.x j s = D.x (P.reflectionPerm j j) 0 := by rw [h, ChevalleyData.x_zero]
    exact opp_ne_self b j (root_eq_of_x_eq D K h' hs).symm
  · rintro rfl; exact ChevalleyData.x_zero _ _

include hspan in
/-- The rank-one subgroup of a simple root is a faithful image of `SL₂`. -/
theorem φ_injective (a : b.support) : Function.Injective (D.φ a K) := by
  rw [injective_iff_map_eq_one]
  intro g hg
  by_cases h : (g : Matrix (Fin 2) (Fin 2) K) 1 0 = 0
  · obtain ⟨t, s, rfl⟩ := sl2_eq_diag_mul_upper g h
    rw [map_mul, ChevalleyData.φ_sl2Diag, ChevalleyData.φ_sl2Upper] at hg
    obtain ⟨hχ, hx⟩ := torusHom_mul_eq_iff D K (χ' := 1) (u' := 1)
      (x_mem_posSub D K (RootPairing.Base.isPos_of_mem_support a.2) s) (D.posSub K).one_mem
      (by rw [hg, map_one, mul_one])
    have ht := corootChar_eq_one_self K hspan a hχ
    have hs := (x_eq_one_iff D K).1 hx
    subst ht; subst hs
    apply Subtype.ext
    simp only [Matrix.SpecialLinearGroup.coe_mul]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [sl2Diag, sl2Upper]
  · obtain ⟨b₁, hb₁, b₂, hb₂, he⟩ := φ_mem_bigCell D K a g h
    rw [hg] at he
    have : D.wn (K := K) a = b₁⁻¹ * b₂⁻¹ := by
      calc D.wn (K := K) a = b₁⁻¹ * (b₁ * D.wn a * b₂) * b₂⁻¹ := by group
        _ = b₁⁻¹ * b₂⁻¹ := by rw [← he]; group
    exact absurd (this ▸ (D.borelSub K).mul_mem ((D.borelSub K).inv_mem hb₁)
      ((D.borelSub K).inv_mem hb₂)) (wn_not_mem_borelSub D K a)

omit [Finite J] [P.IsReduced] in
theorem wn_mul_x_self (i : b.support) (v : K) :
    D.wn i * D.x i v = D.x (P.reflectionPerm i i) (-v) * D.wn i := by
  rw [← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Lower, ChevalleyData.wn, ← map_mul,
    ← map_mul, sl2Weyl_mul_upper']

omit [Finite J] [P.IsReduced] in
theorem wn_mul_x_opp (i : b.support) (v : K) :
    D.wn i * D.x (P.reflectionPerm i i) v = D.x i (-v) * D.wn i := by
  rw [← ChevalleyData.φ_sl2Upper, ← ChevalleyData.φ_sl2Lower, ChevalleyData.wn, ← map_mul,
    ← map_mul, sl2Weyl_mul_lower]

omit [Finite J] [P.IsReduced] in
theorem wsimple_conj (σ : weylPerms b) {α β : b.support} (h : (σ : Equiv.Perm J) β = α) :
    σ * wsimple b β = wsimple b α * σ := by
  apply Subtype.ext
  have hc := (isWeylLike_of_mem b σ.2).conj (β : J)
  rw [h] at hc
  change (σ : Equiv.Perm J) * simplePerm b β = simplePerm b α * σ
  simp only [simplePerm]
  rw [← hc]
  group

include hspan in
/-- **Tits's lemma**; the statement for `x_β` is the root-group part of Matsumoto's
Lemma 7.2(b). -/
theorem nsec_conj_of_eq (σ : weylPerms b) {α β : b.support} (h : (σ : Equiv.Perm J) β = α)
    (v : K) :
    nsec D K σ * D.x β v * (nsec D K σ)⁻¹ = D.x α v ∧
      nsec D K σ * D.x (P.reflectionPerm β β) v * (nsec D K σ)⁻¹ =
        D.x (P.reflectionPerm α α) v := by
  have hβ : b.IsPos ((σ : Equiv.Perm J) β) := h ▸ RootPairing.Base.isPos_of_mem_support α.2
  have hα : b.IsPos ((σ : Equiv.Perm J)⁻¹ α) := by
    rw [← h]; simpa using RootPairing.Base.isPos_of_mem_support β.2
  have hcomm : nsec D K σ * D.wn β = D.wn α * nsec D K σ := by
    rw [← nsec_mul_simple D K hspan σ β hβ, ← nsec_simple_mul D K hspan σ α hα,
      wsimple_conj σ h]
  obtain ⟨c, hc0, hc⟩ := weylSub_conj_x D K (nsec_mem D K σ) β
  obtain ⟨c', hc0', hc'⟩ := weylSub_conj_x D K (nsec_mem D K σ) (P.reflectionPerm β β)
  rw [weylPart_nsec, h] at hc
  rw [weylPart_nsec, weylPerm_opp, h] at hc'
  -- conjugate the factorization of `n_β`
  have key : D.x α c * D.x (P.reflectionPerm α α) (-c') * D.x α c =
      D.x α 1 * D.x (P.reflectionPerm α α) (-1) * D.x α 1 := by
    have e1 := D.wn_eq (K := K) β
    have e2 := D.wn_eq (K := K) α
    have : nsec D K σ * D.wn β * (nsec D K σ)⁻¹ = D.wn α := by
      rw [hcomm, mul_inv_cancel_right]
    rw [e1, e2] at this
    rw [← this, ← mul_one c, ← hc 1, show -c' = c' * (-1) by ring, ← hc' (-1)]
    group
  have key' : D.φ α K (sl2Upper c * sl2Lower (-c') * sl2Upper c) =
      D.φ α K (sl2Upper 1 * sl2Lower (-1) * sl2Upper 1) := by
    simp only [map_mul, ChevalleyData.φ_sl2Upper, ChevalleyData.φ_sl2Lower]
    exact key
  have hm := φ_injective D K hspan α key'
  have e10 := congrArg (fun g : SpecialLinearGroup (Fin 2) K =>
    (g : Matrix (Fin 2) (Fin 2) K) 1 0) hm
  have e00 := congrArg (fun g : SpecialLinearGroup (Fin 2) K =>
    (g : Matrix (Fin 2) (Fin 2) K) 0 0) hm
  simp only [coe_sl2_upper_lower_upper] at e10 e00
  simp at e10 e00
  have hc'1 : c' = 1 := e10
  have hc1 : c = 1 := by
    subst hc'1
    linear_combination -e00
  subst hc1; subst hc'1
  exact ⟨by rw [hc, one_mul], by rw [hc', one_mul]⟩

include hspan in
/-- Tits's lemma when `σ` sends the simple root `β` to the opposite of the simple root `α`. -/
theorem nsec_conj_of_eq_opp (σ : weylPerms b) {α β : b.support}
    (h : (σ : Equiv.Perm J) β = P.reflectionPerm α α) (v : K) :
    nsec D K σ * D.x β v * (nsec D K σ)⁻¹ = D.x (P.reflectionPerm α α) (-v) ∧
      nsec D K σ * D.x (P.reflectionPerm β β) v * (nsec D K σ)⁻¹ = D.x α (-v) := by
  set τ := σ * wsimple b β with hτ
  have hτβ : (τ : Equiv.Perm J) β = α := by
    change (σ : Equiv.Perm J) (P.reflectionPerm β β) = α
    rw [weylPerm_opp, h, opp_opp]
  have hσ : τ * wsimple b β = σ := by
    rw [hτ, mul_assoc, wsimple_mul_self, mul_one]
  have hn : nsec D K σ = nsec D K τ * D.wn β := by
    rw [← nsec_mul_simple D K hspan τ β (hτβ ▸ RootPairing.Base.isPos_of_mem_support α.2), hσ]
  obtain ⟨h1, h2⟩ := nsec_conj_of_eq D K hspan τ hτβ (-v)
  constructor
  · rw [hn]
    calc nsec D K τ * D.wn β * D.x β v * (nsec D K τ * D.wn β)⁻¹ =
        nsec D K τ * (D.wn β * D.x β v) * (D.wn β)⁻¹ * (nsec D K τ)⁻¹ := by group
      _ = nsec D K τ * (D.x (P.reflectionPerm β β) (-v) * D.wn β) * (D.wn β)⁻¹ *
          (nsec D K τ)⁻¹ := by rw [wn_mul_x_self]
      _ = nsec D K τ * D.x (P.reflectionPerm β β) (-v) * (nsec D K τ)⁻¹ := by group
      _ = _ := h2
  · rw [hn]
    calc nsec D K τ * D.wn β * D.x (P.reflectionPerm β β) v * (nsec D K τ * D.wn β)⁻¹ =
        nsec D K τ * (D.wn β * D.x (P.reflectionPerm β β) v) * (D.wn β)⁻¹ *
          (nsec D K τ)⁻¹ := by group
      _ = nsec D K τ * (D.x β (-v) * D.wn β) * (D.wn β)⁻¹ * (nsec D K τ)⁻¹ := by
          rw [wn_mul_x_opp]
      _ = nsec D K τ * D.x β (-v) * (nsec D K τ)⁻¹ := by group
      _ = _ := h1

end Tits

end Langlands.Covering.BrylinskiDeligne.MatsumotoExtension

import Langlands.Endoscopy.Rigid.Global.LocalVanishingLevels
import Langlands.Endoscopy.Rigid.Global.Band
import Langlands.GaloisCohomology.Global.BrauerSequence.HigherDegrees.DegreeThree
import Langlands.Endoscopy.Rigid.LevelProjSurjectiveProof

/-! # Local classes of the characters of the global band die at higher levels

In the proof of Proposition 3.4.5 of *Global rigid inner forms*, Kaletha deduces
the vanishing of the colimit of `H¹(Γ_v, M ι i)` from (3.13) and Lemmas 3.4.3
and 3.4.4(3). We prove this directly in the coordinates of Lemma 3.4.1.
For a place `v`, every locally constant crossed homomorphism of the local Galois
group `Γ_v` (acting through the decomposition map) with values in the finite
character group `M ι i` becomes principal after inflation to a suitable higher
index `j`.

The proof is explicit. Write `Γ = Gal(F̄/F)` and use coordinates
`φ : Place F → Γ/L → ℚ/ℤ` with `Γ` acting by left translation of the argument.

1. The crossed homomorphism `y` vanishes on an open subgroup of `Γ_v`; by the
   closed embedding property of the decomposition map it vanishes on the preimage
   of an open normal subgroup `L₁` of `Γ`. Choosing for every coset `θ ∈ Γ/L₁` a
   representative of its `Γ_v`-orbit and an element `τ_θ` carrying it to `θ`
   (Shapiro's lemma in explicit form), `a(w, θ) = -y(τ_θ)(w, θ)` satisfies
   `a(w, σ⁻¹θ) - a(w, θ) = y(σ)(w, θ)`, is supported on the places of `i`,
   killed by the exponent `N` of `i`, and has vanishing sums over the places.
   Only the local sums of `a` may fail to vanish.
2. Adjoin an auxiliary finite place `v₀` and pass to a level `L₁'` at which the
   local degrees at all finite places of `S' = S ∪ {v₀}` are divisible by `N`.
   The local sums `ξ` of `a` at level `L₁'` then vanish at finite places; they
   are invariant under `Γ_v` and under the local finite quotients.
3. At infinite places the local finite quotients have order `q_w ∣ 2`, so
   `ξ(w, θ)` has a `q_w`-th part `b(w, θ)` killed by `2N`. The function
   `a' = b - δ_{v₀} ∑_{u ∈ S'} b(u, ·)` is `Γ_v`-invariant, has vanishing sums
   over the places, and its local sums agree with `ξ` away from `v₀`.
4. At a level `L` at which the local degree at `v₀` is divisible by `2N`, the
   difference `m = a - a'` lies in `M_{L, 2N, S'}` and `σ m - m` is the inflation
   of `y(σ)`.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Global

open NumberField IsDedekindDomain Galois

universe u

section Division

/-- For `q > 0`, `divNat q x` is a chosen solution `y` of `q • y = x` in `ℚ/ℤ`.
For every `q`, `divNat q 0 = 0`. -/
def divNat (q : ℕ) (x : AddCircle (1 : ℚ)) : AddCircle (1 : ℚ) := by
  classical
  exact if x = 0 then 0 else
    (((Classical.choose (QuotientAddGroup.mk_surjective x) : ℚ) / q : ℚ) : AddCircle (1 : ℚ))

theorem divNat_zero (q : ℕ) : divNat q 0 = 0 := by simp [divNat]

theorem nsmul_divNat {q : ℕ} (hq : q ≠ 0) (x : AddCircle (1 : ℚ)) : q • divNat q x = x := by
  classical
  unfold divNat
  split_ifs with hx
  · rw [smul_zero, hx]
  · rw [← AddCircle.coe_nsmul, nsmul_eq_mul, mul_div_cancel₀ _ (by exact_mod_cast hq)]
    exact Classical.choose_spec (QuotientAddGroup.mk_surjective x)

end Division

section Quot

variable {G : Type*} [Group G]

theorem smul_mul_quot {L : Subgroup G} [L.Normal] (g : G) (θ x : G ⧸ L) :
    g • (θ * x) = (g • θ) * x := by
  obtain ⟨τ, rfl⟩ := QuotientGroup.mk_surjective θ
  obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective x
  exact congrArg (QuotientGroup.mk' L) (mul_assoc g τ ρ).symm

/-- The stabilizer of a coset of a normal subgroup under left translation is the
normal subgroup. -/
theorem mem_of_smul_eq_self {L : Subgroup G} [L.Normal] {g : G} {θ : G ⧸ L}
    (h : g • θ = θ) : g ∈ L := by
  obtain ⟨ρ, rfl⟩ := QuotientGroup.mk_surjective θ
  have h' : ((g * ρ : G) : G ⧸ L) = ρ := h
  rw [QuotientGroup.eq] at h'
  have := ‹L.Normal›.conj_mem _ h' ρ
  have e : ρ * ((g * ρ)⁻¹ * ρ) * ρ⁻¹ = g⁻¹ := by group
  rw [e] at this
  exact inv_mem_iff.mp this

end Quot

theorem quotMap_quotMap {K L : Type u} [Field K] [Field L] [Algebra K L] {a b c : Level K L}
    (h : a ≤ b) (h' : b ≤ c) (h'' : a ≤ c) (θ : c.Quot) :
    quotMap h (quotMap h' θ) = quotMap h'' θ :=
  Langlands.Endoscopy.Rigid.quotMap_quotMap h h' θ

variable {F : Type u} [Field F] [NumberField F] (ι : PlaceEmbeddings F (AlgebraicClosure F))

section LocalSum

/-- Local sums at a place `w`: the sum over the right translates by the local
finite quotient at `w`. -/
def localSum (k : Index F) (f : Place F → k.level.Quot → AddCircle (1 : ℚ)) (w : Place F)
    (θ : k.level.Quot) : AddCircle (1 : ℚ) :=
  ∑ τ : (k.atPlace ι w).Quot, f w (θ * k.incl ι w τ)

variable {ι}

theorem localSum_pull {k k' : Index F} (h : k ≤ k')
    (f : Place F → k.level.Quot → AddCircle (1 : ℚ)) (w : Place F) (θ : k'.level.Quot) :
    localSum ι k' (fun w θ => f w (quotMap h.1 θ)) w θ =
      (fibre (Index.atPlace_le ι h w) 1).card • localSum ι k f w (quotMap h.1 θ) := by
  unfold localSum
  simp only [map_mul, Index.quotMap_incl ι h w]
  exact sum_quotMap_eq_card_fibre_smul (Index.atPlace_le ι h w)
    (fun τ => f w (quotMap h.1 θ * k.incl ι w τ))

theorem localSum_mul_incl (k : Index F) (f : Place F → k.level.Quot → AddCircle (1 : ℚ))
    (w : Place F) (θ : k.level.Quot) (τ : (k.atPlace ι w).Quot) :
    localSum ι k f w (θ * k.incl ι w τ) = localSum ι k f w θ := by
  unfold localSum
  simp only [mul_assoc, ← map_mul]
  exact Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun _ => rfl

end LocalSum

variable {ι}

/-- Explicit Shapiro lemma: if a crossed homomorphism vanishes on the preimage of
the subgroup of a higher index `k`, it becomes the coboundary of a function on
`Γ/L_k` that satisfies all conditions defining the characters of `i` except
possibly the vanishing of local sums. -/
theorem exists_shapiro_primitive {i k : Index F} (h : i ≤ k) (v : Place F)
    (y : Gal(AlgebraicClosure (Completion v)/Completion v) → M ι i)
    (hcoc : ∀ σ τ, y (σ * τ) = y σ + decomp ι v σ • y τ)
    (hy : ∀ σ, decomp ι v σ ∈ k.level.subgroup → y σ = 0) :
    ∃ a : Place F → k.level.Quot → AddCircle (1 : ℚ),
      (∀ w, w ∉ i.places → ∀ θ, a w θ = 0) ∧ (∀ w θ, (i.level.order : ℕ) • a w θ = 0) ∧
      (∀ θ, ∑ w ∈ i.places, a w θ = 0) ∧
      ∀ σ w θ, a w ((decomp ι v σ)⁻¹ • θ) - a w θ = (y σ).val w (quotMap h.1 θ) := by
  classical
  set d := decomp ι v
  have hcocE : ∀ σ τ w θ, (y (σ * τ)).val w θ = (y σ).val w θ + (y τ).val w ((d σ)⁻¹ • θ) :=
    fun σ τ w θ => by rw [hcoc]; rfl
  have hy1 : ∀ w θ, (y 1).val w θ = 0 := fun w θ => by
    have := hcocE 1 1 w θ
    simp only [mul_one, map_one, inv_one, one_smul] at this
    exact left_eq_add.mp this
  let s : Setoid k.level.Quot :=
    { r := fun θ θ' => ∃ σ, d σ • θ = θ'
      iseqv := ⟨fun θ => ⟨1, by simp⟩, fun ⟨σ, hσ⟩ => ⟨σ⁻¹, by rw [← hσ, map_inv, inv_smul_smul]⟩,
        fun ⟨σ, hσ⟩ ⟨σ', hσ'⟩ => ⟨σ' * σ, by rw [map_mul, mul_smul, hσ, hσ']⟩⟩ }
  let r : k.level.Quot → k.level.Quot := fun θ => (Quotient.mk s θ).out
  have hr : ∀ θ, ∃ σ, d σ • r θ = θ := fun θ => Quotient.exact (Quotient.out_eq (Quotient.mk s θ))
  have hr_smul : ∀ σ θ, r (d σ • θ) = r θ := fun σ θ =>
    congrArg Quotient.out (Quotient.sound (s := s) ⟨σ, rfl⟩).symm
  choose τ hτ using hr
  let g : Place F → k.level.Quot → AddCircle (1 : ℚ) := fun w θ => (y (τ θ)).val w (quotMap h.1 θ)
  refine ⟨fun w θ => -g w θ, fun w hw θ => ?_, fun w θ => ?_, fun θ => ?_, fun σ w θ => ?_⟩
  · simp [g, (y (τ θ)).property.1 w hw]
  · simp [g, (y (τ θ)).property.2.1 w]
  · rw [Finset.sum_neg_distrib, (y (τ θ)).property.2.2.2, neg_zero]
  · set θ' := (d σ)⁻¹ • θ with hθ'
    have hrθ : r θ' = r θ := by rw [hθ', ← map_inv]; exact hr_smul _ _
    set ρ := (τ θ')⁻¹ * σ⁻¹ * τ θ with hρ
    have hρfix : d ρ • r θ = r θ := by
      have e1 : d (τ θ) • r θ = θ := hτ θ
      have e2 : (d (τ θ'))⁻¹ • θ' = r θ' := inv_smul_eq_iff.mpr (hτ θ').symm
      calc d ρ • r θ = (d (τ θ'))⁻¹ • ((d σ)⁻¹ • (d (τ θ) • r θ)) := by
            simp only [hρ, map_mul, map_inv, mul_smul]
        _ = r θ := by rw [e1, ← hθ', e2, hrθ]
    have hρ0 : y ρ = 0 := hy ρ (mem_of_smul_eq_self hρfix)
    have hmul : τ θ' * ρ = σ⁻¹ * τ θ := by rw [hρ]; group
    set x := quotMap h.1 θ'
    have hx : (d σ)⁻¹ • quotMap h.1 θ = x := by rw [← quotMap_smul]
    have hx' : (d σ⁻¹)⁻¹ • x = quotMap h.1 θ := by
      rw [map_inv, inv_inv, ← hx, smul_inv_smul]
    have c1 := hcocE (τ θ') ρ w x
    rw [hρ0, hmul] at c1
    have c2 := hcocE σ⁻¹ (τ θ) w x
    rw [hx'] at c2
    have c3 := hcocE σ σ⁻¹ w (quotMap h.1 θ)
    rw [mul_inv_cancel, hy1, hx] at c3
    have c4 : (0 : M ι i).val w ((d (τ θ'))⁻¹ • x) = 0 := rfl
    rw [c4, add_zero] at c1
    change -(y (τ θ')).val w x - -(y (τ θ)).val w (quotMap h.1 θ) = _
    rw [← c1, c2]
    have : (y σ⁻¹).val w x = -(y σ).val w (quotMap h.1 θ) := by
      rw [eq_neg_iff_add_eq_zero, add_comm]; exact c3.symm
    rw [this]
    abel

/-- A locally constant crossed homomorphism of `Γ_v` with values in `M ι i` becomes
principal after inflation to a suitable higher index. This expresses the vanishing
of the colimit of character cohomology used in Kaletha's proof of Proposition 3.4.5
of *Global rigid inner forms*, deduced there from (3.13) and Lemmas 3.4.3 and 3.4.4(3). -/
theorem exists_inflate_eq_smul_sub_self (i : Index F) (v : Place F)
    (y : Gal(AlgebraicClosure (Completion v)/Completion v) → M ι i)
    (hy : IsLocallyConstant y)
    (hcoc : ∀ σ τ, y (σ * τ) = y σ + decomp ι v σ • y τ) :
    ∃ (j : Index F) (h : i ≤ j) (m : M ι j),
      ∀ σ, inflate ι h (y σ) = decomp ι v σ • m - m := by
  classical
  set d := decomp ι v
  have hy1 : y 1 = 0 := by
    have := hcoc 1 1
    rw [mul_one, map_one, one_smul] at this
    exact left_eq_add.mp this
  -- Step 1
  obtain ⟨L₁, hL₁, hL₁y⟩ := exists_openNormalSubgroup_comap_le ι v {σ | y σ = 0}
    (hy.isOpen_fiber 0) hy1 i.level.subgroup
  let k₁ : Index F := ⟨⟨L₁, i.level.order⟩, i.places⟩
  have h₁ : i ≤ k₁ := ⟨⟨fun x hx => hL₁ hx, dvd_rfl⟩, Finset.Subset.refl _⟩
  obtain ⟨a, ha_out, ha_tors, ha_sum, ha_key⟩ :=
    exists_shapiro_primitive h₁ v y hcoc fun σ hσ => hL₁y σ hσ
  -- Step 2
  obtain ⟨v₀⟩ := GaloisCohomology.nonempty_heightOneSpectrum F
  let S' : Finset (Place F) := insert (Sum.inr v₀) i.places
  obtain ⟨L₁', hL₁', hfib₁⟩ := exists_dvd_card_fibre_finset ι k₁ S' (n := i.level.order) i.level.order.ne_zero L₁
  let k₁' : Index F := ⟨⟨L₁', i.level.order⟩, S'⟩
  have h₁₁' : k₁ ≤ k₁' := ⟨⟨fun x hx => hL₁' hx, dvd_rfl⟩, Finset.subset_insert _ _⟩
  have hik₁' : i ≤ k₁' := Index.trans h₁ h₁₁'
  obtain ⟨L, hL, hfib₂⟩ := exists_dvd_card_fibre ι k₁' v₀ (n := 2 * (i.level.order : ℕ)) (by positivity) L₁'
  let j : Index F := ⟨⟨L, 2 * i.level.order⟩, S'⟩
  have h₁'j : k₁' ≤ j := ⟨⟨fun x hx => hL hx, by simp [k₁', j]⟩, Finset.Subset.refl _⟩
  have h₁j : k₁ ≤ j := Index.trans h₁₁' h₁'j
  have hij : i ≤ j := Index.trans h₁ h₁j
  let ξ : Place F → k₁'.level.Quot → AddCircle (1 : ℚ) :=
    localSum ι k₁' fun w θ => a w (quotMap h₁₁'.1 θ)
  have hls_tors : ∀ w θ, (i.level.order : ℕ) • localSum ι k₁ a w θ = 0 := fun w θ => by
    simp only [localSum, Finset.smul_sum]
    exact Finset.sum_eq_zero fun x _ => ha_tors w _
  have hξ_tors : ∀ w θ, (i.level.order : ℕ) • ξ w θ = 0 := fun w θ => by
    simp only [ξ, localSum_pull h₁₁', smul_comm (i.level.order : ℕ), hls_tors, smul_zero]
  have hξ_out : ∀ w, w ∉ i.places → ∀ θ, ξ w θ = 0 := fun w hw θ => by
    simp only [ξ, localSum, ha_out w hw, Finset.sum_const_zero]
  have hξ_fin : ∀ (u : HeightOneSpectrum (𝓞 F)) θ, ξ (Sum.inr u) θ = 0 := fun u θ => by
    by_cases hu : (Sum.inr u : Place F) ∈ S'
    · obtain ⟨e, he⟩ := hfib₁ k₁' h₁₁' le_rfl u hu
      simp only [ξ, localSum_pull h₁₁', he, mul_comm _ e, mul_smul, hls_tors, smul_zero]
    · exact hξ_out _ (fun h' => hu (Finset.mem_insert_of_mem h')) θ
  have hξ_right : ∀ w θ τ, ξ w (θ * k₁'.incl ι w τ) = ξ w θ := fun w θ τ =>
    localSum_mul_incl _ _ w θ τ
  have hξ_inv : ∀ σ w θ, ξ w ((d σ)⁻¹ • θ) = ξ w θ := fun σ w θ => by
    simp only [ξ, localSum]
    have e : ∀ τ : (k₁'.atPlace ι w).Quot,
        a w (quotMap h₁₁'.1 ((d σ)⁻¹ • θ * k₁'.incl ι w τ)) =
          a w (quotMap h₁₁'.1 (θ * k₁'.incl ι w τ)) +
            (inflate ι hik₁' (y σ)).val w (θ * k₁'.incl ι w τ) := fun τ => by
      rw [← smul_mul_quot, quotMap_smul, inflate_apply, ← quotMap_quotMap h₁.1 h₁₁'.1 hik₁'.1,
        ← ha_key σ w]
      abel
    rw [Finset.sum_congr rfl fun τ _ => e τ, Finset.sum_add_distrib,
      (inflate ι hik₁' (y σ)).property.2.2.1 w θ, add_zero]
  -- Step 3
  let q : Place F → ℕ := fun w => Nat.card (k₁'.atPlace ι w).Quot
  have hq : ∀ w, q w ≠ 0 := fun w => Nat.card_pos.ne'
  let b : Place F → k₁'.level.Quot → AddCircle (1 : ℚ) := fun w θ => divNat (q w) (ξ w θ)
  have hb_q : ∀ w θ, q w • b w θ = ξ w θ := fun w θ => nsmul_divNat (hq w) _
  have hb_tors : ∀ w θ, (2 * (i.level.order : ℕ)) • b w θ = 0 := by
    rintro (u | u) θ
    · obtain ⟨e, he⟩ := card_atPlace_quot_dvd_two ι k₁' u
      rw [he, mul_assoc, mul_comm, mul_smul, mul_smul]
      change e • (i.level.order : ℕ) • q (Sum.inl u) • b (Sum.inl u) θ = 0
      rw [hb_q, hξ_tors, smul_zero]
    · simp only [b, hξ_fin, divNat_zero, smul_zero]
  have hb_out : ∀ w, w ∉ S' → ∀ θ, b w θ = 0 := fun w hw θ => by
    simp only [b, hξ_out w (fun h' => hw (Finset.mem_insert_of_mem h')), divNat_zero]
  let B : k₁'.level.Quot → AddCircle (1 : ℚ) := fun θ => ∑ u ∈ S', b u θ
  let a' : Place F → k₁'.level.Quot → AddCircle (1 : ℚ) :=
    fun w θ => b w θ - if w = Sum.inr v₀ then B θ else 0
  have hv₀ : (Sum.inr v₀ : Place F) ∈ S' := Finset.mem_insert_self _ _
  have ha'_out : ∀ w, w ∉ S' → ∀ θ, a' w θ = 0 := fun w hw θ => by
    have hne : w ≠ Sum.inr v₀ := fun h' => hw (h' ▸ hv₀)
    simp only [a', hb_out w hw, hne, ↓reduceIte, sub_zero]
  have ha'_tors : ∀ w θ, (2 * (i.level.order : ℕ)) • a' w θ = 0 := fun w θ => by
    simp only [a', smul_sub, hb_tors, zero_sub, neg_eq_zero]
    split_ifs
    · simp only [B, Finset.smul_sum, hb_tors, Finset.sum_const_zero]
    · exact smul_zero _
  have ha'_sum : ∀ θ, ∑ w ∈ S', a' w θ = 0 := fun θ => by
    simp only [a', Finset.sum_sub_distrib, Finset.sum_ite_eq', hv₀, ↓reduceIte]
    exact sub_self _
  have ha'_inv : ∀ σ w θ, a' w ((d σ)⁻¹ • θ) = a' w θ := fun σ w θ => by
    simp only [a', B, b, hξ_inv]
  have ha'_ls : ∀ w, w ≠ Sum.inr v₀ → ∀ θ, localSum ι k₁' a' w θ = ξ w θ := fun w hw θ => by
    simp only [localSum, a', hw, ↓reduceIte, sub_zero, b, hξ_right, Finset.sum_const,
      Finset.card_univ]
    rw [← Nat.card_eq_fintype_card]
    exact hb_q w θ
  -- Step 4
  let mf : Place F → j.level.Quot → AddCircle (1 : ℚ) :=
    fun w θ => a w (quotMap h₁j.1 θ) - a' w (quotMap h₁'j.1 θ)
  have hpull : ∀ w θ, localSum ι j (fun w θ => a w (quotMap h₁j.1 θ)) w θ =
      (fibre (Index.atPlace_le ι h₁'j w) 1).card • ξ w (quotMap h₁'j.1 θ) := fun w θ => by
    rw [← localSum_pull h₁'j]
    simp only [quotMap_quotMap h₁₁'.1 h₁'j.1 h₁j.1]
  have hm : mf ∈ characters ι j := by
    refine ⟨fun w hw θ => ?_, fun w θ => ?_, fun w θ => ?_, fun θ => ?_⟩
    · simp only [mf, ha_out w (fun h' => hw (Finset.mem_insert_of_mem h')), ha'_out w hw,
        sub_zero]
    · change (2 * (i.level.order : ℕ)) • mf w θ = 0
      simp only [mf, smul_sub, ha'_tors, sub_zero]
      rw [mul_smul, ha_tors, smul_zero]
    · change localSum ι j mf w θ = 0
      have hsplit : localSum ι j mf w θ =
          localSum ι j (fun w θ => a w (quotMap h₁j.1 θ)) w θ -
            localSum ι j (fun w θ => a' w (quotMap h₁'j.1 θ)) w θ := by
        simp only [localSum, mf, Finset.sum_sub_distrib]
      rw [hsplit, hpull, localSum_pull h₁'j, ← smul_sub]
      by_cases hw : w = Sum.inr v₀
      · subst hw
        obtain ⟨e, he⟩ := hfib₂ j h₁'j le_rfl
        rw [he, mul_comm, mul_smul, smul_sub]
        have h1 : (2 * (i.level.order : ℕ)) • ξ (Sum.inr v₀) (quotMap h₁'j.1 θ) = 0 := by
          rw [mul_smul, hξ_tors, smul_zero]
        have h2 : (2 * (i.level.order : ℕ)) • localSum ι k₁' a' (Sum.inr v₀) (quotMap h₁'j.1 θ) = 0 := by
          simp only [localSum, Finset.smul_sum, ha'_tors, Finset.sum_const_zero]
        rw [h1, h2, sub_zero, smul_zero]
      · rw [ha'_ls w hw, sub_self, smul_zero]
    · change ∑ w ∈ S', mf w θ = 0
      simp only [mf, Finset.sum_sub_distrib, ha'_sum, sub_zero]
      rw [← Finset.sum_subset (Finset.subset_insert _ _)
        (fun w _ hw => ha_out w hw (quotMap h₁j.1 θ))]
      exact ha_sum _
  refine ⟨j, hij, ⟨mf, hm⟩, fun σ => ?_⟩
  ext w θ
  change (y σ).val w (quotMap hij.1 θ) = mf w ((d σ)⁻¹ • θ) - mf w θ
  simp only [mf, quotMap_smul, ha'_inv]
  rw [← quotMap_quotMap h₁.1 h₁j.1 hij.1, ← ha_key σ w]
  abel

end Langlands.Endoscopy.Rigid.Global

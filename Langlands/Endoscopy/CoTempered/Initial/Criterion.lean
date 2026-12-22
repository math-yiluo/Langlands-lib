import Langlands.Endoscopy.CoTempered.Initial.FullDerivative

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR
open scoped Classical
attribute [local instance] FullBlock.fi FullBlock.fj

universe w v a i
variable {W : Type w} {c : W} {d : ℕ}

private theorem shorten_filter (φ : Multiset (W × ℕ)) :
    (φ.filter (· ≠ (c,d))).map (shortenLabel (c,d)) = φ.filter (· ≠ (c,d)) := by
  convert Multiset.map_congr (f := shortenLabel (c,d)) (g := id)
    (s := φ.filter (· ≠ (c,d))) rfl (fun x hx =>
      by simp [shortenLabel, (Multiset.mem_filter.mp hx).2]) using 1
  simp

private theorem shorten_all (φ : Multiset (W × ℕ)) (hd : 2 < d) :
    φ.map (shortenLabel (c,d)) = lowerBlocks c d φ := by
  have h := Multiset.filter_add_not (fun x => x = (c,d)) φ
  rw [Multiset.filter_eq', add_comm] at h
  conv => lhs; rw [← h]
  rw [Multiset.map_add, shorten_filter, Multiset.map_replicate, lowerBlocks, ite_eq_left hd]
  simp [shortenLabel]

theorem shortened {ι κ : Type*} [Fintype ι] [Fintype κ]
    {P : GoodFamily ι} {Q : GoodFamily κ} (A : JordanShortening P Q (c,d)) :
    Finset.univ.val.map (fun j => shortenLabel (c,d) (A.label (A.f j))) =
      lowerBlocks c d (Finset.univ.val.map A.label) := by
  change (Finset.univ : Finset κ).val.map
    (shortenLabel (c,d) ∘ A.label ∘ A.f) = _
  rw [← Multiset.map_map, ← Multiset.map_map, ← Finset.map_val]
  by_cases hd : d = 2
  · have h : Finset.univ.map A.f = Finset.univ.filter (fun j => A.label j ≠ (c,d)) := by
      ext j
      simp only [Finset.mem_map, Finset.mem_univ, true_and, Finset.mem_filter]
      change j ∈ Set.range A.f ↔ _
      have hm := A.missing j
      simp only [hd, and_true] at hm ⊢
      exact not_iff_not.mp (by rw [hm,not_not])
    rw [h, Finset.filter_val, lowerBlocks, ite_eq_right (by omega), add_zero, Multiset.filter_map]
    have ht := shorten_filter (c := c) (d := d) (Finset.univ.val.map A.label)
    rwa [Multiset.filter_map] at ht
  · have hs : Function.Surjective A.f := by
      intro j
      change j ∈ Set.range A.f
      exact Classical.byContradiction fun hn => hd ((A.missing j).mp hn).2
    rw [Finset.map_univ_of_surjective hs]
    have h : 1 < d := A.length
    exact shorten_all _ (by omega)

variable [DecidableEq W] {U : Type a}
    {S : DerivativeSystem.{w,v} W} {σ : S.Rep} {q : U}
    {D : Module.End ℕ (U →₀ ℕ)}

/-- Match a full derivative with the raw iterate in natural multiplicities.
Every member of the target packet uses the retained occurrences. -/
structure FullBlock.Output (B : FullBlock S σ q D c d) (f : S.Rep ↪ U) : Prop where
  source : S.param σ = Finset.univ.val.map B.A.label
  power : let k := (S.param σ).count (c,d)
          (D ^ k) (Finsupp.single q 1) = (S.deriv c d σ).elim 0
            (fun τ => Finsupp.single (f τ) k.factorial)
  target : ∀ y : B.M.Occ, ∃ τ,
    f τ = B.z (B.M.label y) ∧
    S.param τ = Finset.univ.val.map (fun j => shortenLabel (c,d) (B.A.label (B.A.f j))) ∧
    ∀ j b n, shortenLabel (c,d) (B.A.label (B.A.f j)) = (b,n) →
      B.M.pairing y (B.Q.gen j) = S.gen τ b n

variable {B : FullBlock S σ q D c d} {f : S.Rep ↪ U}

theorem FullBlock.Output.vanish (H : B.Output f) (hc : (c,d) ∈ S.param σ) :
    S.deriv c d σ = none ↔
      (3 ≤ d ∧ (c, d - 2) ∈ S.param σ ∧ S.gen σ c d ≠ S.gen σ c (d - 2)) ∨
      (d = 2 ∧ S.gen σ c 2 = -1) := by
  have h := B.top.power_zero_iff B.rank B.x
  rw [B.label, H.power] at h
  rw [B.exceptional_iff hc, ← h]
  cases S.deriv c d σ <;> simp [Nat.factorial_ne_zero]

theorem FullBlock.Output.member (H : B.Output f) {τ : S.Rep}
    (ht : S.deriv c d σ = some τ) :
    S.param τ = lowerBlocks c d (S.param σ) ∧
    ∀ j b n, shortenLabel (c,d) (B.A.label (B.A.f j)) = (b,n) →
      S.gen τ b n = B.L.pairing B.x (B.P.gen (B.A.f j)) := by
  have hp := H.power
  dsimp only at hp
  rw [ht, Option.elim_some] at hp
  obtain ⟨y, hy, _⟩ := B.top.existsUnique_member B.x (by
    intro hz
    have h := B.rank.power_zero hz
    rw [B.label, hp] at h
    exact (Finsupp.single_ne_zero.mpr (Nat.factorial_ne_zero _)) h)
  have hχ := (B.top.eq_single_iff B.x y).mp hy
  have hpow := B.top.power_single B.rank B.x y hχ
  rw [B.label,hp] at hpow
  obtain ⟨τ', he, hφ, hg⟩ := H.target y
  have eq : τ = τ' := f.injective
    ((Finsupp.single_left_injective (Nat.factorial_ne_zero _) hpow).trans he.symm)
  subst τ'
  refine ⟨by rw [hφ, shortened B.A, H.source], ?_⟩
  intro j b n h
  rw [hχ, B.A.respects.quotient_gen, hg _ _ _ h]

theorem FullBlock.Output.gen_eq (H : B.Output f) {τ : S.Rep}
    (ht : S.deriv c d σ = some τ) {b : W} {n : ℕ} (hm : (b,n) ∈ S.param σ)
    (hkeep : (b,n) = (c,d) → d ≠ 2) :
    let z := shortenLabel (c,d) (b,n)
    S.gen τ z.1 z.2 = S.gen σ b n := by
  obtain ⟨x,hx⟩ := (B.mem b n).mp hm
  have hr : x ∈ Set.range B.A.f := by
    by_contra he
    obtain ⟨hl,h2⟩ := (B.A.missing x).mp he
    exact hkeep (hx.symm.trans hl) h2
  obtain ⟨j,rfl⟩ := hr
  exact ((H.member ht).2 j _ _ (by rw [hx])).trans (B.gen _ _ _ hx)

/-- The input for the characters of the good family also covers parameters
with no block of length greater than one. -/
def AtGenerator (z : ℂ) : Prop :=
  ∃ (ι : Type i) (_ : Fintype ι) (P : GoodFamily ι) (χ : AddChar P.Full ℂ)
    (j : ι), z = χ (P.gen j)

theorem AtGenerator.square {z : ℂ} (h : AtGenerator z) : z ^ 2 = 1 := by
  obtain ⟨ι, fi, P, χ, j, rfl⟩ := h
  have he : e j + e j = 0 := by
    funext a
    exact CharTwo.add_self_eq_zero (e j a)
  rw [GoodFamily.gen, sq, ← AddChar.map_add_eq_mul, ← map_add, he, map_zero,
    AddChar.map_zero_eq_one]

theorem checkCriterion (S : DerivativeSystem.{w,v} W) (f : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (hbase : ∀ σ c d, d ≤ 1 → (c,d) ∈ S.param σ → AtGenerator (S.gen σ c d))
    (h : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ∃ B : FullBlock S σ (f σ) (D c d) c d, B.Output f) :
    S.Criterion := by
  constructor
  · intro σ c d hm
    by_cases hd : 2 ≤ d
    · obtain ⟨B,_⟩ := h σ c d hd hm
      obtain ⟨x,hx⟩ := (B.mem _ _).mp hm
      exact AtGenerator.square ⟨B.ι, B.fi, B.P, B.L.pairing B.x, x, (B.gen x _ _ hx).symm⟩
    · exact (hbase σ c d (by omega) hm).square
  · intro σ c d hd hm
    obtain ⟨_,H⟩ := h σ c d hd hm
    exact H.vanish hm
  · intro σ τ c d hd hm ht
    obtain ⟨_,H⟩ := h σ c d hd hm
    exact (H.member ht).1
  · intro σ τ c d hd hm ht
    obtain ⟨_,H⟩ := h σ c d (by omega) hm
    simpa [shortenLabel] using H.gen_eq ht hm (fun _ => by omega)
  · intro σ τ c d hd hm ht b n hb hne
    obtain ⟨_,H⟩ := h σ c d hd hm
    simpa [shortenLabel,hne] using H.gen_eq ht hb (fun he => (hne he).elim)

/-- Full derivatives in the ascent and pair calculations. -/
theorem checkFullCoefficients (S : DerivativeSystem.{w,v} W) (f : S.Rep ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (h : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ∃ B : FullBlock S σ (f σ) (D c d) c d, B.Output f) :
    (∀ σ τ c d, 3 ≤ d → (S.param σ).count (c,d) = 1 → S.deriv c d σ = some τ →
      D c d (Finsupp.single (f σ) 1) = Finsupp.single (f τ) 1) ∧
    (∀ σ τ c d, 3 ≤ d → (S.param σ).count (c,d) = 2 → S.deriv c d σ = some τ →
      (D c d ^ 2) (Finsupp.single (f σ) 1) = Finsupp.single (f τ) 2) ∧
    (∀ σ c d, 3 ≤ d → (S.param σ).count (c,d) = 3 → S.deriv c d σ = none →
      (D c d ^ (S.param σ).count (c,d)) (Finsupp.single (f σ) 1) = 0) := by
  refine ⟨?_,?_,?_⟩
  · intro σ τ c d hd hk ht
    obtain ⟨_,H⟩ := h σ c d (by omega) (Multiset.count_pos.mp (by omega))
    simpa [hk,ht] using H.power
  · intro σ τ c d hd hk ht
    obtain ⟨_,H⟩ := h σ c d (by omega) (Multiset.count_pos.mp (by omega))
    simpa [hk,ht,Nat.factorial] using H.power
  · intro σ c d hd hk ht
    obtain ⟨_,H⟩ := h σ c d (by omega) (Multiset.count_pos.mp (by omega))
    simpa [ht] using H.power

end Langlands.Endoscopy.CoTempered

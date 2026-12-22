import Langlands.Endoscopy.CoTempered.Initial.Criterion

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Packet ECR
open scoped Classical
attribute [local instance] FullBlock.fi FullBlock.fj

universe w v a b i p₁ p₂ r₁ r₂ o₁ o₂
variable {W : Type w} {V : Type v} {U : Type a}

/-- Read an irreducible label in the support, taking `none` for empty support
on the specified set of labels. -/
def readJacquet (j : V ↪ U) (x : U →₀ ℕ) : Option V :=
  if h : ∃ τ, x (j τ) ≠ 0 then some h.choose else none

theorem readJacquet_single (j : V ↪ U) (τ : V) {m : ℕ} (hm : m ≠ 0) :
    readJacquet j (Finsupp.single (j τ) m) = some τ := by
  have h : ∃ t, Finsupp.single (j τ) m (j t) ≠ 0 := ⟨τ, by simpa using hm⟩
  rw [readJacquet, dite_eq_left h]
  exact congrArg some (by
    by_contra hne
    exact h.choose_spec (Finsupp.single_eq_of_ne (j.injective.ne hne)))

private theorem movePair {c : W} {d : ℕ} {φ : Multiset (W × ℕ)} (hd : 2 < d)
    (ha : (c,d) ∉ φ) :
    lowerBlocks c d (φ + Multiset.replicate 2 (c,d)) =
      φ + Multiset.replicate 2 (c,d-2) := by
  have hf : φ.filter (· ≠ (c,d)) = φ :=
    Multiset.filter_eq_self.mpr fun _ hx he => ha (he ▸ hx)
  simp [lowerBlocks, hd, Multiset.filter_add, hf, Multiset.replicate_succ,
    Multiset.count_eq_zero.mpr ha]

variable [DecidableEq W]

/-- The derivative system obtained from a packet labelling and the ordinary
Jacquet operators, before imposing the packet comparison. -/
def jacquetSystem (φ : V → Multiset (W × ℕ)) (η : V → W → ℕ → ℂ) (j : V ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ)) : DerivativeSystem.{w,v} W where
  Rep := V
  param := φ
  gen := η
  deriv c d σ :=
    readJacquet j ((D c d ^ (φ σ).count (c,d)) (Finsupp.single (j σ) 1))

variable {S : DerivativeSystem.{w,v} W} {σ : S.Rep} {c : W} {d : ℕ}
    {F : Module.End ℕ (U →₀ ℕ)}

/-- Matching the two packet tables to the parameter and character functions.
This only uses data on the two packets. -/
structure FullBlock.Labels (j : S.Rep ↪ U) (B : FullBlock S σ (j σ) F c d) : Prop where
  source : S.param σ = Finset.univ.val.map B.A.label
  target : ∀ y : B.M.Occ, ∃ τ,
    j τ = B.z (B.M.label y) ∧
    S.param τ = Finset.univ.val.map (fun p => shortenLabel (c,d) (B.A.label (B.A.f p))) ∧
    ∀ p b n, shortenLabel (c,d) (B.A.label (B.A.f p)) = (b,n) →
      B.M.pairing y (B.Q.gen p) = S.gen τ b n

theorem FullBlock.Labels.output {j : S.Rep ↪ U} {B : FullBlock S σ (j σ) F c d}
    (L : B.Labels j)
    (hread : S.deriv c d σ =
      readJacquet j ((F ^ (S.param σ).count (c,d)) (Finsupp.single (j σ) 1))) :
    B.Output j := by
  refine ⟨L.source, ?_, L.target⟩
  dsimp only
  rw [hread]
  by_cases hz : (F ^ (S.param σ).count (c,d)) (Finsupp.single (j σ) 1) = 0
  · simp [hz, readJacquet]
  obtain ⟨y, hy, _⟩ := B.top.existsUnique_member B.x (by
    intro h
    apply hz
    rw [← B.label]
    exact B.rank.power_zero h)
  obtain ⟨τ,he,_⟩ := L.target y
  have hp := B.top.power_single B.rank B.x y ((B.top.eq_single_iff B.x y).mp hy)
  rw [B.label, ← he] at hp
  rw [hp, readJacquet_single _ _ (Nat.factorial_ne_zero _)]
  rfl

theorem jacquetSystem_top (φ : V → Multiset (W × ℕ)) (η : V → W → ℕ → ℂ) (j : V ↪ U)
    (D : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (h : ∀ σ c d, 2 ≤ d → (c,d) ∈ φ σ →
      ∃ B : FullBlock.{w,v,a,p₁,p₂,r₁,r₂,o₁,o₂} (jacquetSystem φ η j D) σ (j σ) (D c d) c d,
        FullBlock.Labels (S := jacquetSystem φ η j D) (σ := σ) j B) :
    ∀ σ c d, 2 ≤ d → (c,d) ∈ φ σ →
      ∃ B : FullBlock.{w,v,a,p₁,p₂,r₁,r₂,o₁,o₂} (jacquetSystem φ η j D) σ (j σ) (D c d) c d,
        B.Output j := by
  intro σ c d hd hm
  obtain ⟨B,H⟩ := h σ c d hd hm
  exact ⟨B,H.output rfl⟩

/-- Start at length `d` and apply two ordinary derivatives at each of the
`l` successive exponents. The empty chain acts as the identity. -/
def doubleJacquet (D : W → ℕ → Module.End ℕ (U →₀ ℕ)) (c : W) :
    ℕ → ℕ → Module.End ℕ (U →₀ ℕ)
  | _, 0 => 1
  | d, l+1 => doubleJacquet D c (d-2) l * D c d ^ 2

variable (j : S.Rep ↪ U) (D : W → ℕ → Module.End ℕ (U →₀ ℕ))
    (htop : ∀ σ c d, 2 ≤ d → (c,d) ∈ S.param σ →
      ∃ B : FullBlock.{w,v,a,p₁,p₂,r₁,r₂,o₁,o₂} S σ (j σ) (D c d) c d, B.Output j)

include htop in
theorem doubleJacquet_chain (hS : S.Criterion) (φ : Multiset (W × ℕ)) (c : W)
    (l d : ℕ) (σ : S.Rep) (hd : 2 * l ≤ d)
    (hp : S.param σ = φ + Multiset.replicate 2 (c,d))
    (hgap : ∀ e, (c,e) ∈ φ → e ≤ d - 2*l) :
    doubleJacquet D c d l (Finsupp.single (j σ) 1) =
      (S.chain c d l σ).elim 0 (fun τ => Finsupp.single (j τ) (2 ^ l)) := by
  induction l generalizing d σ with
  | zero => simp [doubleJacquet, DerivativeSystem.chain_zero]
  | succ l ih =>
    have ha : (c,d) ∉ φ := fun h => by have := hgap d h; omega
    have hk : (S.param σ).count (c,d) = 2 := by
      rw [hp, Multiset.count_add, Multiset.count_eq_zero.mpr ha, Multiset.count_replicate_self]
    have hm : (c,d) ∈ S.param σ := Multiset.count_pos.mp (by omega)
    obtain ⟨_, H⟩ := htop σ c d (by omega) hm
    have hpow := H.power
    dsimp only at hpow
    rw [hk, show Nat.factorial 2 = 2 by decide] at hpow
    rw [doubleJacquet, Module.End.mul_apply, hpow, DerivativeSystem.chain_succ]
    cases hτ : S.deriv c d σ with
    | none => simp
    | some τ =>
      simp only [Option.elim_some, Option.bind_some]
      rcases Nat.eq_zero_or_pos l with rfl | hl
      · simp [doubleJacquet, DerivativeSystem.chain_zero]
      have hφ : S.param τ = φ + Multiset.replicate 2 (c,d-2) := by
        rw [hS.param_deriv σ τ c d (by omega) hm hτ, hp]
        exact movePair (by omega) ha
      have hnext := ih (d-2) τ (by omega) hφ (fun e he => by have := hgap e he; omega)
      rw [show Finsupp.single (j τ) (2 : ℕ) = (2 : ℕ) • Finsupp.single (j τ) 1 by
        simp [Finsupp.smul_single], map_smul, hnext]
      cases S.chain c (d-2) l τ <;> simp [Finsupp.smul_single, pow_succ']

include htop in
theorem initialInputs_of_jacquet (hS : S.Criterion) (T : Setting.{w,v,b} S)
    (hB : T.initialBlocks)
    (hlower : ∀ π, T.IsHNT π → ¬(∃ e, (T.b,e) ∈ T.φ₀ ∧ T.n ≤ e) →
      0 < (T.n - T.dLow) / 2 →
      doubleJacquet D T.b T.n ((T.n - T.dLow) / 2)
        (Finsupp.single (j (T.dual π)) 1) ≠ 0)
    (hbranch : ¬Even T.n → (∀ e, (T.b,e) ∉ T.φ₀) →
      ∃ π π', π ≠ π' ∧ T.IsHNT π ∧ T.IsHNT π') :
    T.Inputs := by
  refine ⟨?_,?_,hbranch⟩
  · intro π hπ hu hlt hne
    obtain ⟨hm,_,_⟩ := upperNeighbor_spec (upperLengths_nonempty_iff.mpr hu)
    change (T.b,T.dUp) ∈ T.φ₀ at hm
    have hp := T.parity _ hm
    simp only [Nat.even_iff] at hp
    have hn := T.n_pos
    obtain ⟨_,hz⟩ := hB T.b T.dUp (by omega) hm
    obtain ⟨l, he⟩ := Nat.exists_eq_succ_of_ne_zero
      (show (T.dUp - T.n) / 2 ≠ 0 by omega)
    rw [he, DerivativeSystem.chain_succ, hz] at hne
    exact (hne rfl).elim
  · intro π hπ hu
    rcases Nat.eq_zero_or_pos ((T.n - T.dLow) / 2) with he | hpos
    · simp [he, DerivativeSystem.chain_zero]
    have hgap : ∀ e, (T.b,e) ∈ T.φ₀ → e ≤ T.n - 2*((T.n - T.dLow)/2) := by
      intro e hm
      have hlt : e < T.n := lt_of_not_ge (fun h => hu ⟨e,hm,h⟩)
      have hmax := (lowerNeighbor_spec (lowerLengths_nonempty_iff.mpr ⟨e,hm,hlt⟩)).2.2 e hm hlt
      change e ≤ T.dLow at hmax
      omega
    intro hz
    apply hlower π hπ hu hpos
    rw [doubleJacquet_chain j D htop hS T.φ₀ T.b _ T.n (T.dual π) (by omega)
      (T.param π) hgap, hz]
    rfl

end Langlands.Endoscopy.CoTempered

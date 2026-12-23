import Langlands.Endoscopy.Rigid.LevelArchimedean

/-! # A power-compatible family of `2`-cocycles with invariants `1/n`

For a Galois extension `K/F` with group `Γ`, an additive isomorphism `inv : H²(Γ, Kˣ) ≅ ℚ/ℤ`
and divisible `Kˣ`, there are locally constant `2`-cocycles `c_n : Γ × Γ → Kˣ`, one for every
degree `n ≥ 1`, with `inv [c_n] = 1/n`, `c_n(1, 1) = 1` and the exact relations
`c_{rn}^r = c_n`. They are obtained from a chain `ζ_k` with `inv [ζ_k] = 1/k!` and
`ζ_{k+1}^{k+1} = ζ_k`, by `c_n = ζ_n^{(n-1)!}`; each step of the chain extracts a `(k+1)`-th root
of a cocycle up to a coboundary, using that `Kˣ` is divisible.
-/

noncomputable section

namespace Langlands.Endoscopy.Rigid.Distinguished

open CategoryTheory ProfiniteCohomology GaloisCohomology ClassFieldTheory.Local

universe u

section Cocycle

variable {G : Type u} [Group G] [TopologicalSpace G] {A : Type u} [CommGroup A]
  [MulDistribMulAction G A]

theorem isTwoCocycle_mul {c₁ c₂ : G → G → A} (h₁ : IsTwoCocycle c₁) (h₂ : IsTwoCocycle c₂) :
    IsTwoCocycle fun σ τ => c₁ σ τ * c₂ σ τ := by
  refine ⟨h₁.1.mul h₂.1, fun σ τ ρ => ?_⟩
  rw [smul_mul']
  calc σ • c₁ τ ρ * σ • c₂ τ ρ * (c₁ σ (τ * ρ) * c₂ σ (τ * ρ)) =
        (σ • c₁ τ ρ * c₁ σ (τ * ρ)) * (σ • c₂ τ ρ * c₂ σ (τ * ρ)) := mul_mul_mul_comm _ _ _ _
    _ = (c₁ σ τ * c₁ (σ * τ) ρ) * (c₂ σ τ * c₂ (σ * τ) ρ) := by rw [h₁.2, h₂.2]
    _ = _ := mul_mul_mul_comm _ _ _ _

theorem isTwoCocycle_pow {c : G → G → A} (hc : IsTwoCocycle c) (n : ℕ) :
    IsTwoCocycle fun σ τ => c σ τ ^ n :=
  hc.map (powMonoidHom n) fun σ a => (smul_pow' σ a n).symm

theorem isTwoCocycle_inv {c : G → G → A} (hc : IsTwoCocycle c) :
    IsTwoCocycle fun σ τ => (c σ τ)⁻¹ :=
  hc.map invMonoidHom fun σ a => (smul_inv' σ a).symm

theorem isTwoCocycle_one : IsTwoCocycle fun _ _ : G => (1 : A) :=
  ⟨IsLocallyConstant.const 1, fun σ _ _ => by rw [smul_one]⟩

/-- The coboundary `σ b(τ) · b(στ)⁻¹ · b(σ)` of a `1`-cochain `b`. -/
def coboundary (b : G → A) (σ τ : G) : A :=
  σ • b τ * (b (σ * τ))⁻¹ * b σ

omit [TopologicalSpace G] in
theorem coboundary_cocycle (b : G → A) (σ τ ρ : G) :
    σ • coboundary b τ ρ * coboundary b σ (τ * ρ) =
      coboundary b σ τ * coboundary b (σ * τ) ρ := by
  simp only [coboundary, smul_mul', smul_inv', ← mul_smul, mul_assoc]
  apply Additive.ofMul.injective
  simp only [ofMul_mul, ofMul_inv]
  abel

end Cocycle

variable {F K : Type u} [Field F] [Field K] [Algebra F K] [IsGalois F K]

section Units

theorem isLocallyConstant_smul_units {X : Type*} [TopologicalSpace X] {p : X → K ≃ₐ[F] K}
    (hp : Continuous p) {b : X → Kˣ} (hb : IsLocallyConstant b) :
    IsLocallyConstant fun x => p x • b x :=
  (isLocallyConstant_ρ_apply (unitsModule F K) hp
    (ψ := fun x => (Additive.ofMul (b x) : Additive Kˣ)) (hb.comp _)).comp Additive.toMul

theorem isTwoCocycle_coboundary {b : (K ≃ₐ[F] K) → Kˣ} (hb : IsLocallyConstant b) :
    IsTwoCocycle (coboundary b) := by
  refine ⟨?_, coboundary_cocycle b⟩
  have h1 : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => p.1 • b p.2 :=
    isLocallyConstant_smul_units continuous_fst (hb.comp_continuous continuous_snd)
  have h2 : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => b (p.1 * p.2) :=
    hb.comp_continuous (continuous_fst.mul continuous_snd)
  have h3 : IsLocallyConstant fun p : (K ≃ₐ[F] K) × (K ≃ₐ[F] K) => b p.1 :=
    hb.comp_continuous continuous_fst
  exact (h1.mul h2.inv).mul h3

open Classical in
/-- The class in `H²(Γ, Kˣ)` of a locally constant `2`-cocycle `c : Γ × Γ → Kˣ`; it is `0` when
`c` is not a cocycle. -/
def unitsClass (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) : cohomology (unitsModule F K) 2 :=
  if hc : IsTwoCocycle c then cohomologyπ (mulRep (G := K ≃ₐ[F] K) Kˣ) 2 (cocycleOfFun c hc)
  else 0

theorem unitsClass_of {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c) :
    unitsClass c = cohomologyπ (mulRep (G := K ≃ₐ[F] K) Kˣ) 2 (cocycleOfFun c hc) :=
  dite_eq_left hc

theorem unitsClass_eq_zero {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c)
    (hcb : IsTwoCoboundary c) : unitsClass c = 0 := by
  rw [unitsClass_of hc]
  exact (isTwoCoboundary_iff c hc).1 hcb

theorem isTwoCoboundary_of_unitsClass_eq_zero {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ}
    (hc : IsTwoCocycle c) (h : unitsClass c = 0) : IsTwoCoboundary c := by
  rw [unitsClass_of hc] at h
  exact (isTwoCoboundary_iff c hc).2 h

theorem unitsClass_one : unitsClass (fun _ _ : K ≃ₐ[F] K => (1 : Kˣ)) = 0 :=
  unitsClass_eq_zero isTwoCocycle_one ⟨fun _ => 1, IsLocallyConstant.const 1, fun _ _ => by simp⟩

theorem unitsClass_mul {c₁ c₂ : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (h₁ : IsTwoCocycle c₁)
    (h₂ : IsTwoCocycle c₂) :
    unitsClass (fun σ τ => c₁ σ τ * c₂ σ τ) = unitsClass c₁ + unitsClass c₂ := by
  rw [unitsClass_of (isTwoCocycle_mul h₁ h₂), unitsClass_of h₁, unitsClass_of h₂]
  refine Eq.trans ?_ (map_add _ _ _)
  congr 1
  apply cocycles_ext
  rw [map_add, cochainOf_add, cochainOf_cocycleOfFun, cochainOf_cocycleOfFun,
    cochainOf_cocycleOfFun]
  rfl

theorem unitsClass_pow {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c) (n : ℕ) :
    unitsClass (fun σ τ => c σ τ ^ n) = n • unitsClass c := by
  induction n with
  | zero =>
    simp only [pow_zero, zero_smul]
    exact unitsClass_one
  | succ n ih =>
    simp only [pow_succ]
    rw [unitsClass_mul (isTwoCocycle_pow hc n) hc, ih, succ_nsmul]

theorem unitsClass_inv {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c) :
    unitsClass (fun σ τ => (c σ τ)⁻¹) = -unitsClass c := by
  have h := unitsClass_mul hc (isTwoCocycle_inv hc)
  simp only [mul_inv_cancel] at h
  rw [unitsClass_one] at h
  exact (neg_eq_of_add_eq_zero_right h.symm).symm

/-- Every class of `H²(Γ, Kˣ)` is the class of a locally constant `2`-cocycle. -/
theorem exists_unitsClass_eq (x : cohomology (unitsModule F K) 2) :
    ∃ c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ, IsTwoCocycle c ∧ unitsClass c = x := by
  obtain ⟨z, rfl⟩ := cohomologyπ_surjective (mulRep (G := K ≃ₐ[F] K) Kˣ) 2 x
  refine ⟨_, isTwoCocycle_cochainOf z, ?_⟩
  rw [unitsClass_of (isTwoCocycle_cochainOf z), cocycleOfFun_cochainOf]

/-- Root extraction: if `Kˣ` has `k`-th roots and `k x` is the class of `c`, then some cocycle of
class `x` has `k`-th power exactly `c`. -/
theorem exists_root_cocycle {k : ℕ} (hdiv : ∀ a : Kˣ, ∃ b : Kˣ, b ^ k = a)
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c)
    (x : cohomology (unitsModule F K) 2) (hx : k • x = unitsClass c) :
    ∃ c' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ,
      IsTwoCocycle c' ∧ unitsClass c' = x ∧ ∀ σ τ, c' σ τ ^ k = c σ τ := by
  obtain ⟨e, he, rfl⟩ := exists_unitsClass_eq x
  have hd : IsTwoCocycle fun σ τ => e σ τ ^ k * (c σ τ)⁻¹ :=
    isTwoCocycle_mul (isTwoCocycle_pow he k) (isTwoCocycle_inv hc)
  have hd0 : unitsClass (fun σ τ => e σ τ ^ k * (c σ τ)⁻¹) = 0 := by
    rw [unitsClass_mul (isTwoCocycle_pow he k) (isTwoCocycle_inv hc), unitsClass_pow he, hx,
      unitsClass_inv hc, add_neg_cancel]
  obtain ⟨b, hb, hbd⟩ := isTwoCoboundary_of_unitsClass_eq_zero hd hd0
  choose r hr using hdiv
  let β : (K ≃ₐ[F] K) → Kˣ := fun σ => (r (b σ))⁻¹
  have hβ : IsLocallyConstant β := hb.comp fun a => (r a)⁻¹
  have hδ : IsTwoCocycle (coboundary β) := isTwoCocycle_coboundary hβ
  refine ⟨fun σ τ => e σ τ * coboundary β σ τ, isTwoCocycle_mul he hδ, ?_, fun σ τ => ?_⟩
  · rw [unitsClass_mul he hδ, unitsClass_eq_zero hδ ⟨β, hβ, fun _ _ => rfl⟩, add_zero]
  · have hβk : ∀ ρ, β ρ ^ k = (b ρ)⁻¹ := fun ρ => by
      change (r (b ρ))⁻¹ ^ k = (b ρ)⁻¹
      rw [inv_pow, hr]
    have h := hbd σ τ
    calc (e σ τ * coboundary β σ τ) ^ k =
          e σ τ ^ k * (σ • β τ ^ k * (β (σ * τ) ^ k)⁻¹ * β σ ^ k) := by
          simp only [coboundary, mul_pow, inv_pow, smul_pow']
      _ = e σ τ ^ k * (σ • b τ * (b (σ * τ))⁻¹ * b σ)⁻¹ := by
          rw [hβk, hβk, hβk, smul_inv', mul_inv, mul_inv, inv_inv]
      _ = c σ τ := by
          rw [← h, mul_inv, inv_inv, mul_inv_cancel_left]

/-- The normalization `c(σ, τ) · (σ c(1, 1))⁻¹` of a cocycle. -/
def normalize (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) (σ τ : K ≃ₐ[F] K) : Kˣ :=
  c σ τ * (σ • c 1 1)⁻¹

omit [IsGalois F K] in
theorem normalize_eq_mul (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) :
    normalize c = fun σ τ => c σ τ * coboundary (fun _ => (c 1 1)⁻¹) σ τ := by
  funext σ τ
  simp only [normalize, coboundary, smul_inv', inv_inv, mul_inv_cancel_right]

theorem isTwoCocycle_normalize {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c) :
    IsTwoCocycle (normalize c) := by
  rw [normalize_eq_mul]
  exact isTwoCocycle_mul hc (isTwoCocycle_coboundary (IsLocallyConstant.const _))

theorem unitsClass_normalize {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsTwoCocycle c) :
    unitsClass (normalize c) = unitsClass c := by
  have hb : IsLocallyConstant fun _ : K ≃ₐ[F] K => (c 1 1)⁻¹ := IsLocallyConstant.const _
  rw [normalize_eq_mul, unitsClass_mul hc (isTwoCocycle_coboundary hb),
    unitsClass_eq_zero (isTwoCocycle_coboundary hb) ⟨_, hb, fun _ _ => rfl⟩, add_zero]

omit [IsGalois F K] in
theorem normalize_one_one (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) : normalize c 1 1 = 1 := by
  simp [normalize]

omit [IsGalois F K] in
theorem normalize_pow (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) (k : ℕ) (σ τ : K ≃ₐ[F] K) :
    normalize c σ τ ^ k = normalize (fun σ τ => c σ τ ^ k) σ τ := by
  simp only [normalize, mul_pow, inv_pow, smul_pow']

omit [IsGalois F K] in
theorem normalize_of_one_one {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (h : c 1 1 = 1) :
    normalize c = c := by
  funext σ τ
  simp [normalize, h]

end Units

section Chain

variable (inv : cohomology (unitsModule F K) 2 ≃+ RationalModIntegers)

/-- A normalized locally constant `2`-cocycle with invariant `1/k!`. -/
def IsChainCocycle (k : ℕ) (c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ) : Prop :=
  IsTwoCocycle c ∧ c 1 1 = 1 ∧ inv (unitsClass c) = rationalClass (1 / (k.factorial : ℚ))

theorem isChainCocycle_zero : IsChainCocycle inv 0 fun _ _ => 1 := by
  refine ⟨isTwoCocycle_one, rfl, ?_⟩
  rw [unitsClass_one, map_zero, Nat.factorial_zero, Nat.cast_one, div_one]
  exact ((QuotientAddGroup.eq_zero_iff (1 : ℚ)).2 (AddSubgroup.mem_zmultiples 1)).symm

theorem exists_chain_step (hdiv : ∀ n : ℕ, 0 < n → ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a) {k : ℕ}
    {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ} (hc : IsChainCocycle inv k c) :
    ∃ c' : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ,
      IsChainCocycle inv (k + 1) c' ∧ ∀ σ τ, c' σ τ ^ (k + 1) = c σ τ := by
  obtain ⟨hc, hc1, hcinv⟩ := hc
  set x := inv.symm (rationalClass (1 / ((k + 1).factorial : ℚ))) with hxdef
  have hx : (k + 1) • x = unitsClass c := by
    apply inv.injective
    rw [map_nsmul, hxdef, AddEquiv.apply_symm_apply, hcinv, ← map_nsmul]
    congr 1
    rw [nsmul_eq_mul, Nat.factorial_succ, Nat.cast_mul]
    have : (k.factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos k).ne'
    push_cast
    field_simp
  obtain ⟨c', hc', hc'x, hc'k⟩ := exists_root_cocycle (hdiv (k + 1) k.succ_pos) hc x hx
  refine ⟨normalize c', ⟨isTwoCocycle_normalize hc', normalize_one_one c', ?_⟩, fun σ τ => ?_⟩
  · rw [unitsClass_normalize hc', hc'x, hxdef, AddEquiv.apply_symm_apply]
  · rw [normalize_pow]
    simp only [hc'k]
    rw [normalize_of_one_one hc1]

variable (hdiv : ∀ n : ℕ, 0 < n → ∀ a : Kˣ, ∃ b : Kˣ, b ^ n = a)

/-- The chain `ζ_k` of normalized cocycles with `inv [ζ_k] = 1/k!` and
`ζ_{k+1}^{k+1} = ζ_k`. -/
def chain : (k : ℕ) → {c : (K ≃ₐ[F] K) → (K ≃ₐ[F] K) → Kˣ // IsChainCocycle inv k c}
  | 0 => ⟨fun _ _ => 1, isChainCocycle_zero inv⟩
  | k + 1 => ⟨Classical.choose (exists_chain_step inv hdiv (chain k).2),
      (Classical.choose_spec (exists_chain_step inv hdiv (chain k).2)).1⟩

theorem chain_succ_pow (k : ℕ) (σ τ : K ≃ₐ[F] K) :
    (chain inv hdiv (k + 1)).1 σ τ ^ (k + 1) = (chain inv hdiv k).1 σ τ :=
  (Classical.choose_spec (exists_chain_step inv hdiv (chain inv hdiv k).2)).2 σ τ

theorem chain_pow {k l : ℕ} (hkl : k ≤ l) (m : ℕ) (hm : l.factorial = m * k.factorial)
    (σ τ : K ≃ₐ[F] K) : (chain inv hdiv l).1 σ τ ^ m = (chain inv hdiv k).1 σ τ := by
  induction l, hkl using Nat.le_induction generalizing m with
  | base =>
    have : m = 1 := by
      have h : 1 * k.factorial = m * k.factorial := by rw [one_mul]; exact hm
      exact (Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k) h).symm
    rw [this, pow_one]
  | succ l hkl ih =>
    obtain ⟨m', hm'⟩ := Nat.factorial_dvd_factorial hkl
    have hmm : m = (l + 1) * m' := by
      apply Nat.eq_of_mul_eq_mul_right (Nat.factorial_pos k)
      rw [← hm, Nat.factorial_succ, hm']
      ring
    rw [hmm, pow_mul, chain_succ_pow, ih m' (by rw [hm', mul_comm])]

/-- The cocycle at degree `n`: `c_n = ζ_n^{(n-1)!}`. -/
def degreeCocycle (n : ℕ) (σ τ : K ≃ₐ[F] K) : Kˣ :=
  (chain inv hdiv n).1 σ τ ^ (n - 1).factorial

theorem isTwoCocycle_degreeCocycle (n : ℕ) : IsTwoCocycle (degreeCocycle inv hdiv n) :=
  isTwoCocycle_pow (chain inv hdiv n).2.1 _

theorem degreeCocycle_one_left (n : ℕ) (τ : K ≃ₐ[F] K) : degreeCocycle inv hdiv n 1 τ = 1 := by
  rw [degreeCocycle, (chain inv hdiv n).2.1.apply_one_left, (chain inv hdiv n).2.2.1, one_pow]

theorem degreeCocycle_one_right (n : ℕ) (σ : K ≃ₐ[F] K) : degreeCocycle inv hdiv n σ 1 = 1 := by
  rw [degreeCocycle, (chain inv hdiv n).2.1.apply_one_right, (chain inv hdiv n).2.2.1, smul_one,
    one_pow]

theorem degreeCocycle_pow {n r : ℕ} (hn : 0 < n) (hr : 0 < r) (σ τ : K ≃ₐ[F] K) :
    degreeCocycle inv hdiv (r * n) σ τ ^ r = degreeCocycle inv hdiv n σ τ := by
  have hle : n ≤ r * n := Nat.le_mul_of_pos_left n hr
  obtain ⟨M, hM⟩ := Nat.factorial_dvd_factorial hle
  have hrn : 0 < r * n := Nat.mul_pos hr hn
  have key : (r * n - 1).factorial * r = M * (n - 1).factorial := by
    apply Nat.eq_of_mul_eq_mul_left hn
    calc n * ((r * n - 1).factorial * r) = (r * n) * (r * n - 1).factorial := by ring
      _ = (r * n).factorial := Nat.mul_factorial_pred hrn.ne'
      _ = (n * (n - 1).factorial) * M := by rw [hM, Nat.mul_factorial_pred hn.ne']
      _ = n * (M * (n - 1).factorial) := by ring
  simp only [degreeCocycle]
  rw [← pow_mul, key, pow_mul,
    chain_pow inv hdiv hle M (by rw [hM, mul_comm])]

theorem inv_unitsClass_degreeCocycle {n : ℕ} (hn : 0 < n) :
    inv (unitsClass (degreeCocycle inv hdiv n)) = rationalClass (1 / (n : ℚ)) := by
  have hdef : degreeCocycle inv hdiv n =
      fun σ τ => (chain inv hdiv n).1 σ τ ^ (n - 1).factorial := rfl
  rw [hdef, unitsClass_pow (chain inv hdiv n).2.1, map_nsmul, (chain inv hdiv n).2.2.2,
    ← map_nsmul]
  congr 1
  rw [nsmul_eq_mul, ← Nat.mul_factorial_pred hn.ne', Nat.cast_mul]
  have h1 : ((n - 1).factorial : ℚ) ≠ 0 := by exact_mod_cast (Nat.factorial_pos _).ne'
  have h2 : (n : ℚ) ≠ 0 := by exact_mod_cast hn.ne'
  field_simp

end Chain

end Langlands.Endoscopy.Rigid.Distinguished

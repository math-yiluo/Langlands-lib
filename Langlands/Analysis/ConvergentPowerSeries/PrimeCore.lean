import Langlands.Analysis.ConvergentPowerSeries.RootCounting

/-!
# The prime case in adapted coordinates

Variables `Fin (d + 1) ⊕ Fin n`: the variable `Sum.inl 0` is `u`, the variables
`Sum.inl (Fin.succ i)` are `w`, the variables `Sum.inr j` are `x`.
-/

open scoped ENNReal NNReal Topology
open MvPowerSeries Filter

namespace Langlands.Analysis.ConvergentPowerSeries

/-! ### Shifting coefficients by a multi-index -/

section Shift

variable {σ : Type*}

/-- The series whose coefficient at `β` is the coefficient of `K` at `β + γ`. -/
noncomputable def shiftCoeffs (γ : σ →₀ ℕ) (K : MvPowerSeries σ ℂ) : MvPowerSeries σ ℂ :=
  fun β => coeff (β + γ) K

theorem coeff_shiftCoeffs (γ : σ →₀ ℕ) (K : MvPowerSeries σ ℂ) (β : σ →₀ ℕ) :
    coeff β (shiftCoeffs γ K) = coeff (β + γ) K :=
  rfl

theorem isConvergent_shiftCoeffs [Fintype σ] [DecidableEq σ] (γ : σ →₀ ℕ)
    {K : MvPowerSeries σ ℂ} (hK : IsConvergent K) : IsConvergent (shiftCoeffs γ K) := by
  induction γ using Finsupp.induction with
  | zero =>
    have : shiftCoeffs 0 K = K := MvPowerSeries.ext fun β => by rw [coeff_shiftCoeffs, add_zero]
    rwa [this]
  | single_add i k γ _ _ ih =>
    have : shiftCoeffs (Finsupp.single i k + γ) K = shiftCoeff i k (shiftCoeffs γ K) :=
      MvPowerSeries.ext fun β => by
        rw [coeff_shiftCoeffs, coeff_shiftCoeff, coeff_shiftCoeffs, add_assoc]
    rw [this]
    exact isConvergent_shiftCoeff i k ih

end Shift

/-! ### Series of bounded degree in a group of variables -/

section SumVars

variable {κ ν : Type*}

theorem embDomain_inl_inl (v : κ →₀ ℕ) (i : κ) :
    Finsupp.embDomain (Function.Embedding.inl : κ ↪ κ ⊕ ν) v (Sum.inl i) = v i :=
  Finsupp.embDomain_apply_self _ v i

theorem embDomain_inl_inr (v : κ →₀ ℕ) (j : ν) :
    Finsupp.embDomain (Function.Embedding.inl : κ ↪ κ ⊕ ν) v (Sum.inr j) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨i, hi⟩; cases hi)

theorem embDomain_inr_inr (v : ν →₀ ℕ) (j : ν) :
    Finsupp.embDomain (Function.Embedding.inr : ν ↪ κ ⊕ ν) v (Sum.inr j) = v j :=
  Finsupp.embDomain_apply_self _ v j

theorem embDomain_inr_inl (v : ν →₀ ℕ) (i : κ) :
    Finsupp.embDomain (Function.Embedding.inr : ν ↪ κ ⊕ ν) v (Sum.inl i) = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ (by rintro ⟨j, hj⟩; cases hj)

/-- The restriction of an exponent to the variables `κ`. -/
noncomputable def leftPart (β : κ ⊕ ν →₀ ℕ) : κ →₀ ℕ :=
  β.comapDomain Sum.inl Sum.inl_injective.injOn

/-- The restriction of an exponent to the variables `ν`. -/
noncomputable def rightPart (β : κ ⊕ ν →₀ ℕ) : ν →₀ ℕ :=
  β.comapDomain Sum.inr Sum.inr_injective.injOn

theorem leftPart_apply (β : κ ⊕ ν →₀ ℕ) (i : κ) : leftPart β i = β (Sum.inl i) := rfl

theorem rightPart_apply (β : κ ⊕ ν →₀ ℕ) (j : ν) : rightPart β j = β (Sum.inr j) := rfl

theorem eq_embDomain_add_embDomain (β : κ ⊕ ν →₀ ℕ) :
    β = Finsupp.embDomain .inl (leftPart β) + Finsupp.embDomain .inr (rightPart β) := by
  ext x
  cases x with
  | inl i => rw [Finsupp.add_apply, embDomain_inl_inl, embDomain_inr_inl, add_zero, leftPart_apply]
  | inr j => rw [Finsupp.add_apply, embDomain_inl_inr, embDomain_inr_inr, zero_add, rightPart_apply]

/-- The coefficient series of the monomial `x ^ α` (variables `ν`) in a series in the variables
`κ ⊕ ν`. -/
noncomputable def xCoeff (α : ν →₀ ℕ) (K : MvPowerSeries (κ ⊕ ν) ℂ) : MvPowerSeries κ ℂ :=
  killCompl Function.Embedding.inl (shiftCoeffs (Finsupp.embDomain .inr α) K)

theorem coeff_xCoeff (α : ν →₀ ℕ) (K : MvPowerSeries (κ ⊕ ν) ℂ) (γ : κ →₀ ℕ) :
    coeff γ (xCoeff α K) = coeff (Finsupp.embDomain .inl γ + Finsupp.embDomain .inr α) K := by
  rw [xCoeff, coeff_killCompl, coeff_shiftCoeffs]

theorem isConvergent_xCoeff [Fintype κ] [Fintype ν] [DecidableEq κ] [DecidableEq ν]
    (α : ν →₀ ℕ) {K : MvPowerSeries (κ ⊕ ν) ℂ} (hK : IsConvergent K) :
    IsConvergent (xCoeff α K) :=
  isConvergent_killCompl _ (isConvergent_shiftCoeffs _ hK)

/-- The monomial `x ^ α` in the variables `ν`. -/
noncomputable def xMono (α : ν →₀ ℕ) : MvPolynomial (κ ⊕ ν) ℂ :=
  MvPolynomial.monomial (Finsupp.embDomain .inr α) 1

/-- The exponents `α` with `α j < e j` for all `j`. -/
noncomputable def xBox [Fintype ν] [DecidableEq ν] (e : ν → ℕ) : Finset (ν →₀ ℕ) :=
  (Fintype.piFinset fun j => Finset.range (e j)).map Finsupp.equivFunOnFinite.symm.toEmbedding

theorem mem_xBox [Fintype ν] [DecidableEq ν] {e : ν → ℕ} {α : ν →₀ ℕ} :
    α ∈ xBox e ↔ ∀ j, α j < e j := by
  rw [xBox, Finset.mem_map_equiv]
  simp [Fintype.mem_piFinset]

/-- A series whose degree in each variable `j : ν` is `< e j` is a polynomial in these variables
with coefficients series in the variables `κ`. -/
theorem eq_sum_xMono_mul_rename [Fintype ν] [DecidableEq ν] {e : ν → ℕ}
    {K : MvPowerSeries (κ ⊕ ν) ℂ} (hK : ∀ β, coeff β K ≠ 0 → ∀ j, β (Sum.inr j) < e j) :
    K = ∑ α ∈ xBox e, ((xMono α : MvPolynomial (κ ⊕ ν) ℂ) : MvPowerSeries (κ ⊕ ν) ℂ) *
      rename Function.Embedding.inl (xCoeff α K) := by
  classical
  refine MvPowerSeries.ext fun β => ?_
  rw [map_sum]
  have hterm : ∀ α : ν →₀ ℕ, coeff β (((xMono α : MvPolynomial (κ ⊕ ν) ℂ) :
      MvPowerSeries (κ ⊕ ν) ℂ) * rename Function.Embedding.inl (xCoeff α K)) =
      if α = rightPart β then coeff β K else 0 := by
    intro α
    rw [xMono, MvPolynomial.coe_monomial, coeff_monomial_mul]
    by_cases hα : α = rightPart β
    · subst hα
      have hle : Finsupp.embDomain .inr (rightPart β) ≤ β := by
        conv_rhs => rw [eq_embDomain_add_embDomain β]
        exact le_add_self
      rw [ite_eq_left hle, ite_eq_left rfl, one_mul]
      have hsub : β - Finsupp.embDomain .inr (rightPart β) =
          Finsupp.embDomain .inl (leftPart β) := by
        nth_rewrite 1 [eq_embDomain_add_embDomain β]
        exact add_tsub_cancel_right _ _
      rw [hsub, coeff_embDomain_rename, coeff_xCoeff, ← eq_embDomain_add_embDomain]
    · rw [ite_eq_right hα]
      by_cases hle : Finsupp.embDomain .inr α ≤ β
      · rw [ite_eq_left hle, one_mul]
        refine coeff_rename_eq_zero _ _ fun ⟨γ, hγ⟩ => hα ?_
        ext j
        have h1 := congrArg (fun f => f (Sum.inr j)) hγ
        simp only [Finsupp.tsub_apply, embDomain_inr_inr] at h1
        rw [Finsupp.mapDomain_of_notMem_range _ _ (by rintro ⟨i, hi⟩; cases hi)] at h1
        have h2 := hle (Sum.inr j)
        rw [embDomain_inr_inr] at h2
        rw [rightPart_apply]
        omega
      · rw [ite_eq_right hle]
  simp_rw [hterm]
  rw [Finset.sum_ite_eq' (xBox e) (rightPart β) fun _ => coeff β K]
  by_cases hβ : rightPart β ∈ xBox e
  · rw [ite_eq_left hβ]
  · rw [ite_eq_right hβ]
    by_contra h
    exact hβ (mem_xBox.mpr fun j => hK β h j)


theorem xMono_eq_prod [Fintype ν] (α : ν →₀ ℕ) :
    (xMono α : MvPolynomial (κ ⊕ ν) ℂ) = ∏ j, MvPolynomial.X (Sum.inr j) ^ α j := by
  classical
  rw [xMono, MvPolynomial.monomial_eq, map_one, one_mul, Finsupp.prod_embDomain,
    Finsupp.prod_fintype _ _ fun _ => pow_zero _]
  rfl

end SumVars

/-! ### Extension of a polynomial ideal to convergent series -/

section Extension

variable {σ : Type*} [Fintype σ]

/-- The series `F` is the image of an element of the extension of the polynomial ideal `P` to
the ring of convergent series. -/
def IsInExtension (P : Ideal (MvPolynomial σ ℂ)) (F : MvPowerSeries σ ℂ) : Prop :=
  ∃ E ∈ P.map (polynomialToConvergent (σ := σ)), (E : MvPowerSeries σ ℂ) = F

variable {P : Ideal (MvPolynomial σ ℂ)}

omit [Fintype σ] in
theorem coe_polynomial_sub (a b : MvPolynomial σ ℂ) :
    ((a - b : MvPolynomial σ ℂ) : MvPowerSeries σ ℂ) = a - b :=
  map_sub MvPolynomial.coeToMvPowerSeries.ringHom a b

theorem isInExtension_coe {p : MvPolynomial σ ℂ} (hp : p ∈ P) :
    IsInExtension P (p : MvPowerSeries σ ℂ) :=
  ⟨polynomialToConvergent p, Ideal.mem_map_of_mem _ hp, coe_polynomialToConvergent p⟩

theorem IsInExtension.add {F F' : MvPowerSeries σ ℂ} (hF : IsInExtension P F)
    (hF' : IsInExtension P F') : IsInExtension P (F + F') := by
  obtain ⟨E, hE, rfl⟩ := hF
  obtain ⟨E', hE', rfl⟩ := hF'
  exact ⟨E + E', Ideal.add_mem _ hE hE', rfl⟩

theorem IsInExtension.mul_left {A F : MvPowerSeries σ ℂ} (hA : IsConvergent A)
    (hF : IsInExtension P F) : IsInExtension P (A * F) := by
  obtain ⟨E, hE, rfl⟩ := hF
  exact ⟨⟨A, mem_convergentSubalgebra.mpr hA⟩ * E, Ideal.mul_mem_left _ _ hE, rfl⟩

theorem isInExtension_sum {ι : Type*} (s : Finset ι) {F : ι → MvPowerSeries σ ℂ}
    (h : ∀ i ∈ s, IsInExtension P (F i)) : IsInExtension P (∑ i ∈ s, F i) := by
  classical
  induction s using Finset.induction_on with
  | empty => exact ⟨0, Ideal.zero_mem _, by simp⟩
  | insert i s hi ih =>
    rw [Finset.sum_insert hi]
    exact (h i (Finset.mem_insert_self i s)).add
      (ih fun j hj => h j (Finset.mem_insert_of_mem hj))

theorem mem_map_of_isInExtension {E : convergentSubalgebra σ}
    (h : IsInExtension P (E : MvPowerSeries σ ℂ)) :
    E ∈ P.map (polynomialToConvergent (σ := σ)) := by
  obtain ⟨E', hE', h'⟩ := h
  obtain rfl : E' = E := Subtype.ext h'
  exact hE'

end Extension

/-! ### Adapted coordinates -/

section Core

variable {d n : ℕ}

/-- Polynomials in the variables `Fin (d + 1) ⊕ Fin n`. -/
local notation "𝒫" => MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ

/-- Power series in the variables `Fin (d + 1) ⊕ Fin n`. -/
local notation "𝒮" => MvPowerSeries (Fin (d + 1) ⊕ Fin n) ℂ

/-- A polynomial `p(w, u)`, viewed in the variables `Fin (d + 1) ⊕ Fin n` with `u = Sum.inl 0`
and `w i = Sum.inl i.succ`. -/
noncomputable def toBig (p : Polynomial (MvPolynomial (Fin d) ℂ)) :
    MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ :=
  MvPolynomial.rename Sum.inl (mvOfPoly p)

/-- The embedding sending `0` to `Sum.inr j` and `i.succ` to `Sum.inl i.succ`. -/
def xEmb (j : Fin n) : Fin (d + 1) ↪ Fin (d + 1) ⊕ Fin n where
  toFun := (Fin.cons (Sum.inr j) fun i => Sum.inl i.succ : Fin (d + 1) → Fin (d + 1) ⊕ Fin n)
  inj' := by
    intro a b h
    induction a using Fin.cases <;> induction b using Fin.cases <;> simp_all [Fin.succ_inj]

@[simp]
theorem xEmb_zero (j : Fin n) : xEmb (d := d) j 0 = Sum.inr j := rfl

@[simp]
theorem xEmb_succ (j : Fin n) (i : Fin d) : xEmb j i.succ = Sum.inl i.succ := rfl

/-- A polynomial `p(w, x_j)`, viewed in the variables `Fin (d + 1) ⊕ Fin n`. -/
noncomputable def toBigX (j : Fin n) (p : Polynomial (MvPolynomial (Fin d) ℂ)) :
    MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ :=
  MvPolynomial.rename (xEmb j) (mvOfPoly p)

/-- A polynomial `δ(w)`, viewed in the variables `Fin (d + 1) ⊕ Fin n`. -/
noncomputable def wPoly (δ : MvPolynomial (Fin d) ℂ) : MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ :=
  MvPolynomial.rename (fun i => Sum.inl i.succ) δ

theorem coeff_toBigX_ne_zero {j : Fin n} {p : Polynomial (MvPolynomial (Fin d) ℂ)}
    {β : Fin (d + 1) ⊕ Fin n →₀ ℕ} (hβ : ∀ i, β (Sum.inl i) = 0)
    (h : (toBigX j p).coeff β ≠ 0) :
    (p.map (MvPolynomial.eval 0)).coeff (β (Sum.inr j)) ≠ 0 := by
  classical
  obtain ⟨γ, hγβ, hγ⟩ : ∃ γ : Fin (d + 1) →₀ ℕ, γ.mapDomain (xEmb j) = β ∧
      (mvOfPoly p).coeff γ ≠ 0 := by
    by_contra hcon
    push Not at hcon
    exact h (MvPolynomial.coeff_rename_eq_zero _ _ _ hcon)
  rw [← Finsupp.embDomain_eq_mapDomain] at hγβ
  subst hγβ
  have hγ0 : γ = Finsupp.single 0 (γ 0) := by
    ext i
    induction i using Fin.cases with
    | zero => simp
    | succ i =>
      have := hβ i.succ
      rw [← xEmb_succ j i, Finsupp.embDomain_apply_self] at this
      rw [this]
      simp
  rw [← xEmb_zero j, Finsupp.embDomain_apply_self, ← coeff_single_mvOfPoly, ← hγ0,
    MvPolynomial.coeff_coe]
  exact hγ

theorem coeff_single_toBigX (j : Fin n) (p : Polynomial (MvPolynomial (Fin d) ℂ)) (k : ℕ) :
    (toBigX j p).coeff (Finsupp.single (Sum.inr j) k) =
      (p.map (MvPolynomial.eval 0)).coeff k := by
  rw [show Finsupp.single (Sum.inr j) k = Finsupp.embDomain (xEmb j) (Finsupp.single 0 k) by
      rw [Finsupp.embDomain_single, xEmb_zero],
    toBigX, MvPolynomial.coeff_rename_embDomain, ← coeff_single_mvOfPoly, MvPolynomial.coeff_coe]

theorem sub_mem_of_core_aux {P : Ideal (MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} {q : Fin n → Polynomial (MvPolynomial (Fin d) ℂ)}
    (hq : ∀ j, wPoly δ * MvPolynomial.X (Sum.inr j) - toBig (q j) ∈ P) (α : Fin n →₀ ℕ) :
    wPoly δ ^ (∑ j, α j) * xMono α - ∏ j, toBig (q j) ^ α j ∈ P := by
  rw [← Ideal.Quotient.eq, map_mul, xMono_eq_prod, map_pow, map_prod, map_prod,
    ← Finset.prod_pow_eq_pow_sum, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun j _ => ?_
  simp only [map_pow]
  rw [← mul_pow, ← map_mul, Ideal.Quotient.eq.mpr (hq j)]

theorem sub_mem_of_core {P : Ideal (MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ} {q : Fin n → Polynomial (MvPolynomial (Fin d) ℂ)}
    (hq : ∀ j, wPoly δ * MvPolynomial.X (Sum.inr j) - toBig (q j) ∈ P) (α : Fin n →₀ ℕ)
    {N : ℕ} (hN : ∑ j, α j ≤ N) :
    wPoly δ ^ N * xMono α - MvPolynomial.rename Sum.inl
      (MvPolynomial.rename Fin.succ δ ^ (N - ∑ j, α j) * ∏ j, mvOfPoly (q j) ^ α j) ∈ P := by
  have hw : MvPolynomial.rename Sum.inl (MvPolynomial.rename Fin.succ δ) =
      (wPoly δ : MvPolynomial (Fin (d + 1) ⊕ Fin n) ℂ) := by
    rw [MvPolynomial.rename_rename]; rfl
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hN
  have heq : wPoly δ ^ (∑ j, α j + k) * xMono α - MvPolynomial.rename Sum.inl
      (MvPolynomial.rename Fin.succ δ ^ (∑ j, α j + k - ∑ j, α j) *
        ∏ j, mvOfPoly (q j) ^ α j) =
      wPoly δ ^ k * (wPoly δ ^ (∑ j, α j) * xMono α - ∏ j, toBig (q j) ^ α j) := by
    rw [Nat.add_sub_cancel_left, map_mul, map_pow, hw, map_prod]
    simp only [map_pow, toBig]
    ring
  rw [heq]
  exact Ideal.mul_mem_left _ _ (sub_mem_of_core_aux hq α)

/-- The prime case of the analytic Nullstellensatz in adapted coordinates. -/
theorem mem_map_of_core {P : Ideal (𝒫)} [hPp : P.IsPrime]
    {m : Polynomial (MvPolynomial (Fin d) ℂ)} {μ q : Fin n → Polynomial (MvPolynomial (Fin d) ℂ)}
    {δ : MvPolynomial (Fin d) ℂ}
    (hm : m.map (MvPolynomial.eval 0) ≠ 0) (hμ : ∀ j, (μ j).map (MvPolynomial.eval 0) ≠ 0)
    (hmP : toBig m ∈ P) (hμP : ∀ j, toBigX j (μ j) ∈ P)
    (hqP : ∀ j, wPoly δ * MvPolynomial.X (Sum.inr j) - toBig (q j) ∈ P) (hδP : wPoly δ ∉ P)
    (hsimple : ∀ c, MvPolynomial.eval c δ ≠ 0 → ∀ t, (m.map (MvPolynomial.eval c)).eval t = 0 →
      (m.map (MvPolynomial.eval c)).derivative.eval t ≠ 0)
    (hlift : ∀ V ∈ 𝓝 (0 : Fin (d + 1) ⊕ Fin n → ℂ), ∀ᶠ z in 𝓝 (0 : Fin (d + 1) → ℂ),
      MvPolynomial.eval (Fin.tail z) δ ≠ 0 →
      (m.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = 0 →
      ∃ y ∈ V, (∀ f ∈ P, MvPolynomial.eval y f = 0) ∧ y ∘ Sum.inl = z)
    {G : convergentSubalgebra (Fin (d + 1) ⊕ Fin n)}
    (hG : ∀ᶠ y in 𝓝 0, (∀ f ∈ P, MvPolynomial.eval y f = 0) →
      eval (G : 𝒮) y = 0) :
    G ∈ P.map (polynomialToConvergent (σ := Fin (d + 1) ⊕ Fin n)) := by
  classical
  have hGc : IsConvergent (G : 𝒮) :=
    mem_convergentSubalgebra.mp G.2
  -- division by the polynomials `μ j`
  obtain ⟨Q, R, hQ, hR, hGQR, hRred⟩ := exists_eq_sum_mul_add_of_regular
    (t := Sum.inr) Sum.inr_injective
    (a := fun j => ((μ j).map (MvPolynomial.eval 0)).natTrailingDegree)
    (W := Finset.univ.map Function.Embedding.inl) (fun j => by simp)
    (g := fun j => ((toBigX j (μ j) : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ))
    (fun j => isConvergent_coe _)
    (fun j β hβ hlt => by
      by_contra hne
      rw [MvPolynomial.coeff_coe] at hne
      have hβ' : ∀ i, β (Sum.inl i) = 0 := fun i => by
        rw [partialDegree, Finset.sum_map, Finset.sum_eq_zero_iff] at hβ
        exact hβ i (Finset.mem_univ _)
      exact coeff_toBigX_ne_zero hβ' hne (Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt))
    (fun j => by
      rw [MvPolynomial.coeff_coe, coeff_single_toBigX]
      exact fun h => hμ j (Polynomial.trailingCoeff_eq_zero.mp h))
    hGc
  have hGQR' : (G : 𝒮) =
      ∑ j, Q j * ((toBigX j (μ j) : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) + R := hGQR
  -- expansion of the remainder in the variables `x`
  obtain ⟨e, he⟩ : ∃ e : Fin n → ℕ,
      e = fun j => ((μ j).map (MvPolynomial.eval 0)).natTrailingDegree := ⟨_, rfl⟩
  obtain ⟨ρ, hρ⟩ : ∃ ρ : (Fin n →₀ ℕ) → MvPowerSeries (Fin (d + 1)) ℂ,
      ρ = fun α => xCoeff α R := ⟨_, rfl⟩
  have hρc : ∀ α, IsConvergent (ρ α) := fun α => by rw [hρ]; exact isConvergent_xCoeff α hR
  have hRsum : R = ∑ α ∈ xBox e, ((xMono α : 𝒫) : 𝒮) *
      rename Function.Embedding.inl (ρ α) := by
    rw [hρ, he]
    exact eq_sum_xMono_mul_rename hRred
  obtain ⟨N, hN⟩ : ∃ N : ℕ, N = ∑ j, e j := ⟨_, rfl⟩
  have hαN : ∀ α ∈ xBox e, ∑ j, α j ≤ N := fun α hα => by
    rw [hN]; exact Finset.sum_le_sum fun j _ => (mem_xBox.mp hα j).le
  obtain ⟨c, hc⟩ : ∃ c : (Fin n →₀ ℕ) → MvPolynomial (Fin (d + 1)) ℂ,
      c = fun α => MvPolynomial.rename Fin.succ δ ^ (N - ∑ j, α j) *
        ∏ j, mvOfPoly (q j) ^ α j := ⟨_, rfl⟩
  have hD : ∀ α ∈ xBox e, wPoly δ ^ N * xMono α - MvPolynomial.rename Sum.inl (c α) ∈ P :=
    fun α hα => by rw [hc]; exact sub_mem_of_core hqP α (hαN α hα)
  obtain ⟨S₁, hS₁⟩ : ∃ S₁ : MvPowerSeries (Fin (d + 1)) ℂ,
      S₁ = ∑ α ∈ xBox e, ((c α : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) * ρ α := ⟨_, rfl⟩
  have hS₁c : IsConvergent S₁ := by
    rw [hS₁]; exact isConvergent_sum _ fun α _ => (isConvergent_coe _).mul (hρc α)
  -- division by `m`
  obtain ⟨Q₀, S, hQ₀, hS, hS₁eq, hSred⟩ := exists_eq_sum_mul_add_of_regular
    (σ := Fin (d + 1)) (k := 1) (t := fun _ => 0) (fun a b _ => Subsingleton.elim a b)
    (a := fun _ => (m.map (MvPolynomial.eval 0)).natTrailingDegree)
    (W := Finset.univ.erase 0) (fun _ => Finset.notMem_erase 0 _)
    (g := fun _ => ((mvOfPoly m : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ))
    (fun _ => isConvergent_coe _)
    (fun _ β hβ hlt => by
      have hβ0 : β = Finsupp.single 0 (β 0) := by
        ext i
        by_cases hi : i = 0
        · subst hi; simp
        · rw [partialDegree, Finset.sum_eq_zero_iff] at hβ
          rw [hβ i (Finset.mem_erase.mpr ⟨hi, Finset.mem_univ _⟩)]
          simp [Ne.symm hi]
      rw [hβ0, coeff_single_mvOfPoly]
      exact Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hlt)
    (fun _ => by
      rw [coeff_single_mvOfPoly]
      exact fun h => hm (Polynomial.trailingCoeff_eq_zero.mp h))
    hS₁c
  have hS₁eq' : S₁ = Q₀ 0 * ((mvOfPoly m : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) + S := by
    rw [hS₁eq, Fin.sum_univ_one]
  -- the identity `δ ^ N * G - S ∈ P * O`
  have hcoe : ∀ p : MvPolynomial (Fin (d + 1)) ℂ,
      rename Function.Embedding.inl (p : MvPowerSeries (Fin (d + 1)) ℂ) =
        ((MvPolynomial.rename Sum.inl p : 𝒫) :
          𝒮) := fun p => by
    rw [MvPowerSeries.rename_coe]; rfl
  have hrenS : rename Function.Embedding.inl S =
      ∑ α ∈ xBox e, ((MvPolynomial.rename Sum.inl (c α) : 𝒫) :
        𝒮) * rename Function.Embedding.inl (ρ α) -
      rename Function.Embedding.inl (Q₀ 0) * ((toBig m : 𝒫) : 𝒮) := by
    have hSeq : S = S₁ - Q₀ 0 * ((mvOfPoly m : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) := by
      rw [hS₁eq']; ring
    rw [hSeq, hS₁]
    simp only [map_sub, map_mul, map_sum, hcoe, toBig]
  have hident : ((wPoly δ ^ N : 𝒫) : 𝒮) *
      (G : 𝒮) - rename Function.Embedding.inl S =
      ∑ j, (((wPoly δ ^ N : 𝒫) : 𝒮) * Q j) *
        ((toBigX j (μ j) : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) +
      ∑ α ∈ xBox e, rename Function.Embedding.inl (ρ α) *
        ((wPoly δ ^ N * xMono α - MvPolynomial.rename Sum.inl (c α) : 𝒫) :
          𝒮) +
      rename Function.Embedding.inl (Q₀ 0) * ((toBig m : 𝒫) : 𝒮) := by
    have h1 : ∑ j, (((wPoly δ ^ N : 𝒫) : 𝒮) * Q j) *
        ((toBigX j (μ j) : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) =
        ((wPoly δ ^ N : 𝒫) : 𝒮) *
          ∑ j, Q j * ((toBigX j (μ j) : MvPolynomial _ ℂ) : MvPowerSeries _ ℂ) := by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ => mul_assoc _ _ _
    have h2 : ∑ α ∈ xBox e, rename Function.Embedding.inl (ρ α) *
        ((wPoly δ ^ N * xMono α - MvPolynomial.rename Sum.inl (c α) : 𝒫) :
          𝒮) =
        ((wPoly δ ^ N : 𝒫) : 𝒮) * R -
          ∑ α ∈ xBox e, ((MvPolynomial.rename Sum.inl (c α) : 𝒫) :
            𝒮) * rename Function.Embedding.inl (ρ α) := by
      rw [hRsum, Finset.mul_sum, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun α _ => ?_
      rw [coe_polynomial_sub, MvPolynomial.coe_mul]
      ring
    rw [h1, h2, hrenS, hGQR']
    ring
  have hmem : IsInExtension P (((wPoly δ ^ N : 𝒫) : 𝒮) *
      (G : 𝒮) - rename Function.Embedding.inl S) := by
    rw [hident]
    refine ((isInExtension_sum _ fun j _ => ?_).add (isInExtension_sum _ fun α hα => ?_)).add ?_
    · exact (isInExtension_coe (hμP j)).mul_left ((isConvergent_coe _).mul (hQ j))
    · exact (isInExtension_coe (hD α hα)).mul_left (isConvergent_rename _ (hρc α))
    · exact (isInExtension_coe hmP).mul_left (isConvergent_rename _ (hQ₀ 0))
  obtain ⟨E, hEmem, hEcoe⟩ := hmem
  -- `S` vanishes at the points of the branched covering near the origin
  have hEval := eventually_eval_eq_zero_of_mem_map hEmem
  have hEexp : ∀ᶠ y in 𝓝 0, eval (E : 𝒮) y =
      MvPolynomial.eval y (wPoly δ ^ N) * eval (G : 𝒮) y -
        eval S (y ∘ Sum.inl) := by
    rw [hEcoe]
    filter_upwards [((isConvergent_coe (wPoly δ ^ N)).mul hGc).eval_sub_eventuallyEq
      (isConvergent_rename Function.Embedding.inl hS),
      (isConvergent_coe (wPoly δ ^ N)).eval_mul_eventuallyEq hGc] with y h1 h2
    rw [h1, Pi.sub_apply, h2, Pi.mul_apply, eval_coe, eval_rename]
    rfl
  have hSzero : ∀ᶠ z in 𝓝 (0 : Fin (d + 1) → ℂ),
      (m.map (MvPolynomial.eval (Fin.tail z))).eval (z 0) = 0 →
      MvPolynomial.eval (Fin.tail z) δ ≠ 0 → eval S z = 0 := by
    filter_upwards [hlift _ (hG.and (hEval.and hEexp))] with z hz hmz hδz
    obtain ⟨y, ⟨hyG, hyE, hyexp⟩, hyP, rfl⟩ := hz hδz hmz
    rw [hyE hyP, hyG hyP, mul_zero, zero_sub, eq_comm, neg_eq_zero] at hyexp
    exact hyexp
  have hS0 : S = 0 := eq_zero_of_forall_root m
    (fun k hk => Polynomial.coeff_eq_zero_of_lt_natTrailingDegree hk)
    (fun h => hm (Polynomial.trailingCoeff_eq_zero.mp h))
    (d := δ) (fun h => hδP (by rw [h, wPoly, map_zero]; exact P.zero_mem))
    hsimple hS (fun β h => hSred β h 0) hSzero
  -- cancel `δ ^ N`
  rw [hS0, map_zero, sub_zero] at hEcoe
  refine mem_map_of_mul_mem_map (r := wPoly δ ^ N)
    (fun h => hδP (hPp.mem_of_pow_mem N h)) ?_
  have : polynomialToConvergent (wPoly δ ^ N) * G = E := Subtype.ext (by simp [hEcoe])
  rw [this]
  exact hEmem

end Core

end Langlands.Analysis.ConvergentPowerSeries

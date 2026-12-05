import Langlands.Shimura.Satake.ChartCartanDatum

/-! # Support bounds for Satake transforms of chart double cosets

The principal-minor bounds give coordinate and sign-count bounds on the cocharacters
in the support of a transformed double coset. Constant cocharacters give monomials
in the image.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w uΩ

namespace Langlands.Shimura.KottwitzUnramified.Satake

open LevelHecke SatakeAlgebra Global.AdelicFunctoriality

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

local notation "Λc" => localCocharacters E K p n

variable (c : UnramifiedChart σ p n) (hp : IsUnramifiedAt p K) (hn : 0 < n)
variable (Ω : Type uΩ) [Field Ω]

local notation "𝒮" => IwasawaValuation.satake (chartValuation c hp hn) Ω

/-- The Satake transform of the indicator of `K_p μ(p) K_p`. -/
def cartanPolynomial (μ : Λc) : AddMonoidAlgebra Ω Λc :=
  𝒮 (doubleCosetElement Ω c.level (c.cocharPoint μ : LocalPoints σ p)
    (finite_doubleCosets c hp μ))

theorem cartanPolynomial_mem (μ : Λc) : cartanPolynomial c hp hn Ω μ ∈ (𝒮).range :=
  ⟨_, rfl⟩

theorem cartanPolynomial_coeff_ne_zero [CharZero Ω] (μ : Λc) :
    (cartanPolynomial c hp hn Ω μ).coeff μ ≠ 0 := by
  have h := (chartValuation c hp hn).satake_doubleCosetElement_coeff_self_ne_zero Ω
    (c.cocharPoint μ : LocalPoints σ p) (finite_doubleCosets c hp μ)
  rwa [chartValuation_cocharPoint c hp hn μ] at h

theorem cartanPolynomial_subsets {μ l : Λc}
    (hl : (cartanPolynomial c hp hn Ω μ).coeff l ≠ 0) :
    (∀ w, ∑ i, μ.1.1 w i = ∑ i, l.1.1 w i) ∧ l.1.2 = μ.1.2 ∧
      ∀ w (I : Finset (Fin n)) (b : ℤ),
        (∀ J : Finset (Fin n), J.card = I.card → b ≤ ∑ j ∈ J, μ.1.1 w j) →
        b ≤ ∑ i ∈ I, l.1.1 w i := by
  obtain ⟨q, ⟨k, rfl⟩, rfl⟩ := (chartValuation c hp hn).exists_of_satake_doubleCosetElement_coeff_ne_zero
    Ω _ (finite_doubleCosets c hp μ) hl
  exact chartValuation_subsets c hp hn μ k.2

theorem cartanPolynomial_entry_ge {μ l : Λc}
    (hl : (cartanPolynomial c hp hn Ω μ).coeff l ≠ 0) {b : ℤ}
    (hb : ∀ w i, b ≤ μ.1.1 w i) (w : FinitePlacesAbove K p) (i : Fin n) :
    b ≤ l.1.1 w i := by
  classical
  obtain ⟨_, _, hsub⟩ := cartanPolynomial_subsets c hp hn Ω hl
  suffices h : b ≤ ∑ j ∈ ({i} : Finset (Fin n)), l.1.1 w j by simpa using h
  apply hsub
  intro J hJ
  obtain ⟨j, rfl⟩ := Finset.card_eq_one.mp (by simpa using hJ)
  simpa using hb w j

variable (E K p n) in
/-- The cocharacter with scalar matrix exponent `d` at every place. -/
def constantCocharacter (d : ℤ) : Λc :=
  ⟨(fun _ _ => d, 2 * d), fun _ _ => by change d + d = 2 * d; ring⟩

theorem eq_constantCocharacter_of_cartanPolynomial {l : Λc} (d : ℤ)
    (hl : (cartanPolynomial c hp hn Ω (constantCocharacter E K p n d)).coeff l ≠ 0) :
    l = constantCocharacter E K p n d := by
  have hmult : l.1.2 = 2 * d := (cartanPolynomial_subsets c hp hn Ω hl).2.1
  have hlow := cartanPolynomial_entry_ge c hp hn Ω hl (b := d) (fun _ _ => le_rfl)
  apply Subtype.ext
  apply Prod.ext
  · funext w i
    change l.1.1 w i = d
    have h := (mem_localCocharacters l.1).mp l.2 w i
    have h₁ := hlow w i
    have h₂ := hlow (placeConj (E := E) p w) i.rev
    omega
  · exact hmult

theorem single_constantCocharacter_mem [CharZero Ω] (d : ℤ) :
    AddMonoidAlgebra.single (constantCocharacter E K p n d) (1 : Ω) ∈ (𝒮).range := by
  classical
  let μ := constantCocharacter E K p n d
  let P := cartanPolynomial c hp hn Ω μ
  have hne : P.coeff μ ≠ 0 := cartanPolynomial_coeff_ne_zero c hp hn Ω μ
  have hP : P = AddMonoidAlgebra.single μ (P.coeff μ) := by
    apply AddMonoidAlgebra.coeff_injective
    ext l
    by_cases h : l = μ
    · subst l
      simp
    · have hzero : P.coeff l = 0 := by
        by_contra hl
        exact h (eq_constantCocharacter_of_cartanPolynomial c hp hn Ω d hl)
      simp [AddMonoidAlgebra.coeff_single, hzero, h]
  have heq : AddMonoidAlgebra.single μ (1 : Ω) = (P.coeff μ)⁻¹ • P := by
    conv_rhs => arg 2; rw [hP]
    rw [AddMonoidAlgebra.smul_single, smul_eq_mul, inv_mul_cancel₀ hne]
  rw [heq]
  exact (𝒮).range.smul_mem (cartanPolynomial_mem c hp hn Ω μ) _

/-- The indicator of the negative entry in `{-1, 0, 1}`. -/
def negativeEntry (z : ℤ) : ℤ := if z = -1 then 1 else 0

/-- The indicator of the positive entry in `{-1, 0, 1}`. -/
def positiveEntry (z : ℤ) : ℤ := if z = 1 then 1 else 0

private theorem negativeEntry_nonneg (z : ℤ) : 0 ≤ negativeEntry z := by
  unfold negativeEntry
  split <;> omega

private theorem neg_negativeEntry_le {z : ℤ} (hz : -1 ≤ z) : -negativeEntry z ≤ z := by
  unfold negativeEntry
  split <;> omega

private theorem positiveEntry_eq_add_negativeEntry {z : ℤ} (hz : -1 ≤ z ∧ z ≤ 1) :
    positiveEntry z = z + negativeEntry z := by
  unfold positiveEntry negativeEntry
  split <;> split <;> omega

/-- A cocharacter in the support of a double coset with entries in `{-1,0,1}` and
zero multiplier exponent has the same bounds and at most as many entries of each sign
at every place. -/
theorem cartanPolynomial_sign_counts {μ l : Λc} (hμ₀ : μ.1.2 = 0)
    (hμ : ∀ w i, -1 ≤ μ.1.1 w i ∧ μ.1.1 w i ≤ 1)
    (hl : (cartanPolynomial c hp hn Ω μ).coeff l ≠ 0) :
    l.1.2 = 0 ∧ (∀ w i, -1 ≤ l.1.1 w i ∧ l.1.1 w i ≤ 1) ∧
      ∀ w, (∑ i, negativeEntry (l.1.1 w i)) ≤ ∑ i, negativeEntry (μ.1.1 w i) ∧
        (∑ i, positiveEntry (l.1.1 w i)) ≤ ∑ i, positiveEntry (μ.1.1 w i) := by
  classical
  obtain ⟨htot, hmult, hsub⟩ := cartanPolynomial_subsets c hp hn Ω hl
  rw [hμ₀] at hmult
  have hlow := cartanPolynomial_entry_ge c hp hn Ω hl (fun w i => (hμ w i).1)
  have hlrange : ∀ w i, -1 ≤ l.1.1 w i ∧ l.1.1 w i ≤ 1 := by
    intro w i
    refine ⟨hlow w i, ?_⟩
    have h := (mem_localCocharacters l.1).mp l.2 w i
    have h' := hlow (placeConj (E := E) p w) i.rev
    omega
  refine ⟨hmult, hlrange, fun w => ?_⟩
  let I := Finset.univ.filter (fun i => l.1.1 w i = -1)
  have hsum : ∑ i ∈ I, l.1.1 w i = -(∑ i, negativeEntry (l.1.1 w i)) := by
    rw [Finset.sum_filter, ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    by_cases hi : l.1.1 w i = -1 <;> simp [negativeEntry, hi]
  have hneg : (∑ i, negativeEntry (l.1.1 w i)) ≤ ∑ i, negativeEntry (μ.1.1 w i) := by
    have h := hsub w I (-(∑ i, negativeEntry (μ.1.1 w i))) (fun J _ => by
      calc -(∑ i, negativeEntry (μ.1.1 w i)) ≤ -(∑ i ∈ J, negativeEntry (μ.1.1 w i)) :=
            neg_le_neg (Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ =>
              negativeEntry_nonneg _)
        _ = ∑ i ∈ J, -negativeEntry (μ.1.1 w i) := by rw [Finset.sum_neg_distrib]
        _ ≤ ∑ i ∈ J, μ.1.1 w i :=
            Finset.sum_le_sum fun i _ => neg_negativeEntry_le (hμ w i).1)
    rw [hsum] at h
    exact neg_le_neg_iff.mp h
  refine ⟨hneg, ?_⟩
  simp only [positiveEntry_eq_add_negativeEntry (hlrange w _),
    positiveEntry_eq_add_negativeEntry (hμ w _), Finset.sum_add_distrib, htot w]
  exact add_le_add_right hneg _

end Langlands.Shimura.KottwitzUnramified.Satake

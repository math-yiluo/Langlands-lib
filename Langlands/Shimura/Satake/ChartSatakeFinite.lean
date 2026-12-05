import Langlands.Shimura.Satake.ChartSatakeSupport

/-! # Finiteness over the image of the chart Satake transform

Constant cocharacters reduce the multiplier exponent to zero or one. A bounded box in
that part of the lattice generates the group algebra as a module over the image of the
Satake transform. For an exponent outside the box, a gap in its coordinate values
gives a cocharacter with entries `-1`, `0`, `1`. The corresponding Satake polynomial
reduces the exponent to ones with smaller sums of squares.
-/

noncomputable section

open NumberField IsDedekindDomain

set_option autoImplicit false

universe u v w uΩ

namespace Langlands.Shimura.KottwitzUnramified.Satake

open SatakeAlgebra Global.AdelicFunctoriality

section Algebra

variable {Ω Λ : Type*} [Field Ω] [AddCommGroup Λ]
variable {R : Subalgebra Ω (AddMonoidAlgebra Ω Λ)}
variable {M : Submodule R (AddMonoidAlgebra Ω Λ)}

open AddMonoidAlgebra

private theorem single_mem_of_single_one_mem {l : Λ} (hl : single l (1 : Ω) ∈ M) (r : Ω) :
    single l r ∈ M := by
  have h := M.smul_mem (algebraMap Ω R r) hl
  change algebraMap Ω (AddMonoidAlgebra Ω Λ) r * single l 1 ∈ M at h
  rwa [← Algebra.smul_def, smul_single, smul_eq_mul, mul_one] at h

private theorem single_mem_of_polynomial {a b : Λ} {P : AddMonoidAlgebra Ω Λ}
    (hP : P ∈ R) (hcoeff : P.coeff b ≠ 0) (ha : single a (1 : Ω) ∈ M)
    (hother : ∀ l ∈ P.coeff.support, l ≠ b → single (a + l) (1 : Ω) ∈ M) :
    single (a + b) (1 : Ω) ∈ M := by
  classical
  let Q := P.erase b
  have hrem : single a (1 : Ω) * Q ∈ M := by
    rw [← sum_coeff_single Q, Finsupp.sum, Finset.mul_sum]
    apply M.sum_mem
    intro l hl
    have hne : l ≠ b := by
      rintro rfl
      simp [Q, coeff_erase] at hl
    have hlP : l ∈ P.coeff.support := by
      simpa [Q, coeff_erase, hne] using hl
    rw [single_mul_single, one_mul]
    exact single_mem_of_single_one_mem (hother l hlP hne) _
  have hmul := M.smul_mem (⟨P, hP⟩ : R) ha
  change P * single a 1 ∈ M at hmul
  have hsplit : single a 1 * Q + single (a + b) (P.coeff b) = P * single a 1 := by
    calc single a 1 * Q + single (a + b) (P.coeff b) =
        single a 1 * (Q + single b (P.coeff b)) := by
          rw [mul_add, single_mul_single, one_mul]
      _ = P * single a 1 := by rw [erase_add_single, mul_comm]
  rw [← hsplit] at hmul
  have hsub := M.sub_mem hmul hrem
  rw [add_comm, add_sub_cancel_right] at hsub
  have hdiv := M.smul_mem (algebraMap Ω R (P.coeff b)⁻¹) hsub
  change algebraMap Ω (AddMonoidAlgebra Ω Λ) (P.coeff b)⁻¹ * single (a + b) (P.coeff b) ∈ M at hdiv
  rwa [← Algebra.smul_def, smul_single, smul_eq_mul, inv_mul_cancel₀ hcoeff] at hdiv

end Algebra

section Lattice

variable {E : Type u} {K : Type v}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

attribute [local instance] Fintype.ofFinite

local notation "Places" => FinitePlacesAbove K p
local notation "Λc" => localCocharacters E K p n

private def cutEntry (r t x : ℤ) : ℤ :=
  if t < x then 1 else if x < r - t then -1 else 0

private theorem cutEntry_bounds (r t x : ℤ) : -1 ≤ cutEntry r t x ∧ cutEntry r t x ≤ 1 := by
  unfold cutEntry
  split_ifs <;> omega

private def cutCocharacter (l : Λc) (t : ℤ) (hr : l.1.2 ∈ Set.Icc (0 : ℤ) 1) (ht : 2 ≤ t) :
    Λc :=
  ⟨(fun w i => cutEntry l.1.2 t (l.1.1 w i), 0), by
    intro w i
    have h := (mem_localCocharacters l.1).mp l.2 w i
    change cutEntry l.1.2 t (l.1.1 w i) +
      cutEntry l.1.2 t (l.1.1 (placeConj (E := E) p w) i.rev) = 0
    obtain ⟨hr₀, hr₁⟩ := hr
    unfold cutEntry
    split_ifs <;> omega⟩

private def cutCost (r t z : ℤ) : ℤ :=
  2 * t * positiveEntry z + 2 * (t - r) * negativeEntry z

private theorem cut_square_lt {r t x b : ℤ} (hr : r ∈ Set.Icc (0 : ℤ) 1)
    (ht : 2 ≤ t) (hx₁ : x ≠ t) (hx₂ : x ≠ r - t) (hb : -1 ≤ b ∧ b ≤ 1)
    (hne : b ≠ cutEntry r t x) :
    (x - cutEntry r t x + b)^2 + cutCost r t (cutEntry r t x) <
      x^2 + cutCost r t b := by
  obtain ⟨hr₀, hr₁⟩ := hr
  have hb' : b = -1 ∨ b = 0 ∨ b = 1 := by omega
  unfold cutEntry at *
  split_ifs at hne ⊢ <;> rcases hb' with rfl | rfl | rfl <;>
    simp [cutCost, positiveEntry, negativeEntry] at * <;> ring_nf <;> omega

private def cocharSize (l : Λc) : ℕ :=
  (∑ w : Places, ∑ i : Fin n, (l.1.1 w i)^2).toNat

private theorem cocharSize_cut_lt {l : Λc} {t : ℤ}
    (hr : l.1.2 ∈ Set.Icc (0 : ℤ) 1) (ht : 2 ≤ t)
    (hgap : ∀ w i, l.1.1 w i ≠ t)
    (m : Λc) (hm₀ : m.1.2 = 0)
    (hm : ∀ w i, -1 ≤ m.1.1 w i ∧ m.1.1 w i ≤ 1)
    (hcounts : ∀ w, (∑ i, negativeEntry (m.1.1 w i)) ≤
        ∑ i, negativeEntry ((cutCocharacter l t hr ht).1.1 w i) ∧
      (∑ i, positiveEntry (m.1.1 w i)) ≤
        ∑ i, positiveEntry ((cutCocharacter l t hr ht).1.1 w i))
    (hne : m ≠ cutCocharacter l t hr ht) :
    cocharSize (l - cutCocharacter l t hr ht + m) < cocharSize l := by
  let μ := cutCocharacter l t hr ht
  let r := l.1.2
  have hr₁ : r ≤ 1 := hr.2
  have hgap' (w : Places) (i : Fin n) : l.1.1 w i ≠ r - t := by
    have h := (mem_localCocharacters l.1).mp l.2 w i
    have h' := hgap (placeConj (E := E) p w) i.rev
    change l.1.1 w i + l.1.1 (placeConj (E := E) p w) i.rev = r at h
    omega
  have hlt (w : Places) (i : Fin n) (hi : m.1.1 w i ≠ μ.1.1 w i) :
      (l.1.1 w i - μ.1.1 w i + m.1.1 w i)^2 + cutCost r t (μ.1.1 w i) <
        (l.1.1 w i)^2 + cutCost r t (m.1.1 w i) :=
    cut_square_lt hr ht (hgap w i) (hgap' w i) (hm w i) hi
  have hle (w : Places) (i : Fin n) :
      (l.1.1 w i - μ.1.1 w i + m.1.1 w i)^2 + cutCost r t (μ.1.1 w i) ≤
        (l.1.1 w i)^2 + cutCost r t (m.1.1 w i) := by
    by_cases h : m.1.1 w i = μ.1.1 w i
    · rw [h, sub_add_cancel]
    · exact (hlt w i h).le
  have hsome : ∃ w i, m.1.1 w i ≠ μ.1.1 w i := by
    by_contra! h
    exact hne (Subtype.ext (Prod.ext (funext fun w => funext (h w)) hm₀))
  have hsum : (∑ w : Places, ∑ i : Fin n,
      ((l.1.1 w i - μ.1.1 w i + m.1.1 w i)^2 + cutCost r t (μ.1.1 w i))) <
      ∑ w : Places, ∑ i : Fin n, ((l.1.1 w i)^2 + cutCost r t (m.1.1 w i)) := by
    obtain ⟨w, i, hi⟩ := hsome
    exact Finset.sum_lt_sum (fun w _ => Finset.sum_le_sum fun i _ => hle w i)
      ⟨w, Finset.mem_univ _, Finset.sum_lt_sum (fun i _ => hle w i)
        ⟨i, Finset.mem_univ _, hlt w i hi⟩⟩
  have hcost : (∑ w : Places, ∑ i : Fin n, cutCost r t (m.1.1 w i)) ≤
      ∑ w : Places, ∑ i : Fin n, cutCost r t (μ.1.1 w i) := by
    apply Finset.sum_le_sum
    intro w _
    simp only [cutCost, Finset.sum_add_distrib, ← Finset.mul_sum]
    exact add_le_add (mul_le_mul_of_nonneg_left (hcounts w).2 (by omega))
      (mul_le_mul_of_nonneg_left (hcounts w).1 (by omega))
  simp only [Finset.sum_add_distrib] at hsum
  change (∑ w : Places, ∑ i : Fin n, (l.1.1 w i - μ.1.1 w i + m.1.1 w i)^2).toNat <
    (∑ w : Places, ∑ i : Fin n, (l.1.1 w i)^2).toNat
  have hnonneg : 0 ≤ ∑ w : Places, ∑ i : Fin n, (l.1.1 w i - μ.1.1 w i + m.1.1 w i)^2 :=
    Finset.sum_nonneg fun w _ => Finset.sum_nonneg fun i _ => sq_nonneg _
  omega

private def boxBound (K : Type v) [Field K] [NumberField K]
    (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) : ℤ :=
  (Fintype.card (FinitePlacesAbove K p × Fin n) : ℤ) + 2

omit [NumberField E] in
private theorem exists_gap (l : Λc) :
    ∃ t ∈ Set.Icc (2 : ℤ) (boxBound K p n), ∀ w i, l.1.1 w i ≠ t := by
  classical
  let values := Finset.univ.image (fun wi : Places × Fin n => l.1.1 wi.1 wi.2)
  have hv : values.card ≤ Fintype.card (Places × Fin n) := by
    exact Finset.card_image_le.trans_eq Finset.card_univ
  have hc : values.card < (Finset.Icc (2 : ℤ) (boxBound K p n)).card := by
    rw [Int.card_Icc]
    unfold boxBound
    omega
  obtain ⟨t, ht, hnot⟩ := Finset.exists_mem_notMem_of_card_lt_card hc
  refine ⟨t, Finset.mem_Icc.mp ht, fun w i he => hnot ?_⟩
  exact Finset.mem_image.mpr ⟨(w, i), Finset.mem_univ _, he⟩

private def box (E : Type u) (K : Type v)
    [Field E] [NumberField E] [IsTotallyReal E]
    [Field K] [NumberField K] [IsTotallyComplex K]
    [Algebra E K] [Algebra.IsQuadraticExtension E K]
    (p : HeightOneSpectrum (𝓞 ℚ)) (n : ℕ) : Set (localCocharacters E K p n) :=
  {l | l.1.2 ∈ Set.Icc (0 : ℤ) 1 ∧
    ∀ w i, l.1.1 w i ∈ Set.Icc (-boxBound K p n) (boxBound K p n)}

private theorem box_finite : (box E K p n).Finite := by
  classical
  let coord := Set.univ.pi (fun _ : Places => Set.univ.pi (fun _ : Fin n =>
    Set.Icc (-boxBound K p n) (boxBound K p n)))
  have hcoord : coord.Finite :=
    Set.Finite.pi fun _ => Set.Finite.pi fun _ => Set.finite_Icc _ _
  have hfinite := (hcoord.prod (Set.finite_Icc (0 : ℤ) 1)).preimage
    (f := fun l : Λc => l.1) Subtype.val_injective.injOn
  apply hfinite.subset
  intro l hl
  exact ⟨Set.mem_univ_pi.mpr fun w => Set.mem_univ_pi.mpr (hl.2 w), hl.1⟩

end Lattice

section Chart

variable {E : Type u} {K : Type v} {A : Type w}
variable [Field E] [NumberField E] [IsTotallyReal E]
variable [Field K] [NumberField K] [IsTotallyComplex K]
variable [Algebra E K] [Algebra.IsQuadraticExtension E K]
variable [Ring A] [Algebra K A] [Algebra E A] [IsScalarTower E K A]
variable [Algebra ℚ A] [IsScalarTower ℚ E A] [IsScalarTower ℚ K A]
variable {σ : SecondKindInvolution E K A} {p : HeightOneSpectrum (𝓞 ℚ)} {n : ℕ}

variable (c : UnramifiedChart σ p n) (hp : IsUnramifiedAt p K) (hn : 0 < n)
variable (Ω : Type uΩ) [Field Ω] [CharZero Ω]

local notation "Λc" => localCocharacters E K p n
local notation "𝒮" => IwasawaValuation.satake (chartValuation c hp hn) Ω

open AddMonoidAlgebra

/-- The chart's cocharacter group algebra is a finite module over the image of the
unnormalized Satake transform. -/
theorem chartSatake_finite : Module.Finite (𝒮).range (AddMonoidAlgebra Ω Λc) := by
  classical
  let R := (𝒮).range
  let generators : Set (AddMonoidAlgebra Ω Λc) := (fun l : Λc => single l (1 : Ω)) '' box E K p n
  let M := Submodule.span R generators
  have hgen : generators.Finite := box_finite.image _
  have hnormalized (l : Λc) : l.1.2 ∈ Set.Icc (0 : ℤ) 1 → single l (1 : Ω) ∈ M := by
    refine (measure cocharSize).wf.induction
      (C := fun m => m.1.2 ∈ Set.Icc (0 : ℤ) 1 → single m (1 : Ω) ∈ M) l ?_
    intro l ih hr
    by_cases hbox : l ∈ box E K p n
    · exact Submodule.subset_span ⟨l, hbox, rfl⟩
    obtain ⟨t, ht, hgap⟩ := exists_gap l
    let μ := cutCocharacter l t hr ht.1
    have hμ₀ : μ.1.2 = 0 := rfl
    have hμrange (w : FinitePlacesAbove K p) (i : Fin n) :
        -1 ≤ μ.1.1 w i ∧ μ.1.1 w i ≤ 1 := cutEntry_bounds _ _ _
    have hμne : μ ≠ 0 := by
      intro he
      apply hbox
      refine ⟨hr, fun w i => ?_⟩
      have h := congrArg (fun m : Λc => m.1.1 w i) he
      change cutEntry l.1.2 t (l.1.1 w i) = 0 at h
      have hlow : l.1.2 - t ≤ l.1.1 w i := by
        unfold cutEntry at h
        split_ifs at h <;> omega
      have hhigh : l.1.1 w i ≤ t := by
        unfold cutEntry at h
        split_ifs at h <;> omega
      exact ⟨by have := hr.1; have := ht.2; omega, hhigh.trans ht.2⟩
    let a := l - μ
    have ha₀ : a.1.2 = l.1.2 := by change l.1.2 - 0 = l.1.2; simp
    have hsmall : cocharSize a < cocharSize l := by
      have h := cocharSize_cut_lt hr ht.1 hgap (0 : Λc) rfl
        (fun _ _ => by change -1 ≤ (0 : ℤ) ∧ (0 : ℤ) ≤ 1; omega)
        (fun w => by
          change (∑ _ : Fin n, negativeEntry 0) ≤ _ ∧ (∑ _ : Fin n, positiveEntry 0) ≤ _
          simp [negativeEntry, positiveEntry]) (Ne.symm hμne)
      simpa only [add_zero] using h
    have ha : single a (1 : Ω) ∈ M := ih a hsmall (by rwa [ha₀])
    have he : a + μ = l := sub_add_cancel _ _
    rw [← he]
    refine single_mem_of_polynomial (cartanPolynomial_mem c hp hn Ω μ)
      (cartanPolynomial_coeff_ne_zero c hp hn Ω μ) ha ?_
    intro m hm hne
    obtain ⟨hm₀, hmrange, hmcounts⟩ := cartanPolynomial_sign_counts c hp hn Ω hμ₀ hμrange
      (Finsupp.mem_support_iff.mp hm)
    have hsize := cocharSize_cut_lt hr ht.1 hgap m hm₀ hmrange hmcounts hne
    have hmult : (a + m).1.2 = l.1.2 := by
      change a.1.2 + m.1.2 = l.1.2
      rw [ha₀, hm₀, add_zero]
    exact ih _ hsize (by rwa [hmult])
  have hsingle (l : Λc) : single l (1 : Ω) ∈ M := by
    let d := l.1.2 / 2
    let z := constantCocharacter E K p n d
    have hmod : (l - z).1.2 = l.1.2 % 2 := by
      change l.1.2 - 2 * (l.1.2 / 2) = l.1.2 % 2
      omega
    have hr : (l - z).1.2 ∈ Set.Icc (0 : ℤ) 1 := by
      rw [hmod]
      exact ⟨by omega, by omega⟩
    have hshift := M.smul_mem (⟨single z (1 : Ω), single_constantCocharacter_mem c hp hn Ω d⟩ : R)
      (hnormalized (l - z) hr)
    change single z (1 : Ω) * single (l - z) 1 ∈ M at hshift
    rwa [single_mul_single, mul_one, add_comm z, sub_add_cancel] at hshift
  have hmem (P : AddMonoidAlgebra Ω Λc) : P ∈ M := by
    induction P using AddMonoidAlgebra.induction_linear with
    | zero => exact M.zero_mem
    | add a b ha hb => exact M.add_mem ha hb
    | single l b => exact single_mem_of_single_one_mem (hsingle l) b
  have htop : M = ⊤ := top_unique fun _ _ => hmem _
  exact ⟨htop ▸ Submodule.fg_span hgen⟩

end Chart

end Langlands.Shimura.KottwitzUnramified.Satake

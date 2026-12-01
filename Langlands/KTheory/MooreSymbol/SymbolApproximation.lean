import Langlands.KTheory.MooreSymbol.LevelNeighbourhoods
import Langlands.KTheory.MilnorK2Laws
import Mathlib.Data.Nat.Factorization.Basic

/-!
# Steinberg symbols on principal units of a nonarchimedean local field

The first part collects elementary laws of a Steinberg symbol `s` on any field: `s` is a
homomorphism in each variable, and powers, images and products of Steinberg symbols are
Steinberg symbols. The laws `s a (-a) = 1` and skew symmetry are `SteinbergSymbol.neg_self`
and `SteinbergSymbol.swap` of `Langlands.KTheory.MilnorK2Laws`.

The second part is Milnor's Lemma A.9 and the approximation argument of his Main Lemma A.6
(*Introduction to Algebraic K-Theory*, Appendix, printed pp. 169–172), for an arbitrary
Steinberg symbol `T` on a nonarchimedean local field with residue characteristic `p`. There is a
power `P` of `p` such that for every uniformizer `π` and every level `M`, every element of `U_1`
is congruent modulo `U_M` to an element `y` with `T π y ^ P = 1`. If `T` is continuous with
values in a `T₁` topological group, or if its values have an exponent prime to `p`, it follows
that `T a u ^ P = 1` for all `a` and all `u ∈ U_1`.
-/

noncomputable section

namespace Langlands.KTheory.MooreSymbol

open ValuativeRel Langlands.ClassFieldTheory.Local Filter Topology
open scoped WithZero

universe u v w

section Laws

variable {K : Type*} [Field K] {A : Type*} [CommGroup A] (s : SteinbergSymbol K A)

/-- A Steinberg symbol as a homomorphism in its first variable. -/
def leftHom (b : Kˣ) : Kˣ →* A :=
  MonoidHom.mk' (fun a => s a b) fun a₁ a₂ => s.map_mul_left a₁ a₂ b

/-- A Steinberg symbol as a homomorphism in its second variable. -/
def rightHom (a : Kˣ) : Kˣ →* A :=
  MonoidHom.mk' (fun b => s a b) fun b₁ b₂ => s.map_mul_right a b₁ b₂

@[simp] theorem leftHom_apply (a b : Kˣ) : leftHom s b a = s a b := rfl

@[simp] theorem rightHom_apply (a b : Kˣ) : rightHom s a b = s a b := rfl

theorem symbol_one_left (b : Kˣ) : s 1 b = 1 := (leftHom s b).map_one

theorem symbol_one_right (a : Kˣ) : s a 1 = 1 := (rightHom s a).map_one

theorem symbol_inv_left (a b : Kˣ) : s a⁻¹ b = (s a b)⁻¹ := (leftHom s b).map_inv a

theorem symbol_inv_right (a b : Kˣ) : s a b⁻¹ = (s a b)⁻¹ := (rightHom s a).map_inv b

theorem symbol_div_left (a₁ a₂ b : Kˣ) : s (a₁ / a₂) b = s a₁ b / s a₂ b :=
  (leftHom s b).map_div a₁ a₂

theorem symbol_div_right (a b₁ b₂ : Kˣ) : s a (b₁ / b₂) = s a b₁ / s a b₂ :=
  (rightHom s a).map_div b₁ b₂

theorem symbol_pow_left (a b : Kˣ) (k : ℕ) : s (a ^ k) b = s a b ^ k :=
  (leftHom s b).map_pow a k

theorem symbol_pow_right (a b : Kˣ) (k : ℕ) : s a (b ^ k) = s a b ^ k :=
  (rightHom s a).map_pow b k

theorem symbol_zpow_left (a b : Kˣ) (k : ℤ) : s (a ^ k) b = s a b ^ k :=
  (leftHom s b).map_zpow a k

theorem symbol_zpow_right (a b : Kˣ) (k : ℤ) : s a (b ^ k) = s a b ^ k :=
  (rightHom s a).map_zpow b k

theorem symbol_self (a : Kˣ) : s a a = (s a (-1))⁻¹ := by
  have h := s.neg_self a
  rw [← mul_neg_one, s.map_mul_right] at h
  exact eq_inv_of_mul_eq_one_left h

/-- The pointwise power of a Steinberg symbol. -/
def symbolPow (P : ℕ) : SteinbergSymbol K A where
  toFun a b := s a b ^ P
  map_mul_left' a₁ a₂ b := by rw [s.map_mul_left, mul_pow]
  map_mul_right' a b₁ b₂ := by rw [s.map_mul_right, mul_pow]
  steinberg' a b h := by rw [s.steinberg a b h, one_pow]

@[simp] theorem symbolPow_apply (P : ℕ) (a b : Kˣ) : symbolPow s P a b = s a b ^ P := rfl

/-- The image of a Steinberg symbol under a homomorphism of coefficient groups. -/
def symbolMap {B : Type*} [CommGroup B] (f : A →* B) : SteinbergSymbol K B where
  toFun a b := f (s a b)
  map_mul_left' a₁ a₂ b := by rw [s.map_mul_left, map_mul]
  map_mul_right' a b₁ b₂ := by rw [s.map_mul_right, map_mul]
  steinberg' a b h := by rw [s.steinberg a b h, map_one]

@[simp] theorem symbolMap_apply {B : Type*} [CommGroup B] (f : A →* B) (a b : Kˣ) :
    symbolMap s f a b = f (s a b) := rfl

/-- The pair of two Steinberg symbols, with values in the product group. -/
def symbolProd {B : Type*} [CommGroup B] (t : SteinbergSymbol K B) :
    SteinbergSymbol K (A × B) where
  toFun a b := (s a b, t a b)
  map_mul_left' a₁ a₂ b := by rw [s.map_mul_left, t.map_mul_left]; rfl
  map_mul_right' a b₁ b₂ := by rw [s.map_mul_right, t.map_mul_right]; rfl
  steinberg' a b h := by rw [s.steinberg a b h, t.steinberg a b h]; rfl

@[simp] theorem symbolProd_apply {B : Type*} [CommGroup B] (t : SteinbergSymbol K B)
    (a b : Kˣ) : symbolProd s t a b = (s a b, t a b) := rfl

end Laws

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]

local notation "ν" => discreteLocalValuation F

section Uniformizers

/-- A subgroup of `Fˣ` containing every uniformizer is everything: `a = π ^ (k - 1) * (π * u)`
with `π * u` a uniformizer. -/
theorem mem_of_forall_isUniformizer {H : Subgroup Fˣ}
    (h : ∀ π : Fˣ, IsUniformizer F π → π ∈ H) (a : Fˣ) : a ∈ H := by
  set π₀ := localUniformizer F
  have hπ₀ : IsUniformizer F π₀ := isUniformizer_localUniformizer
  obtain ⟨k, hk⟩ : ∃ k : ℤ, ν (a : F) = WithZero.exp k :=
    ⟨_, (WithZero.exp_log ((Valuation.ne_zero_iff ν).mpr a.ne_zero)).symm⟩
  set u : Fˣ := a * π₀ ^ k with hu_def
  have hu : IsUniformizer F (π₀ * u) := by
    unfold IsUniformizer
    rw [hu_def, Units.val_mul, Units.val_mul, Units.val_zpow_eq_zpow_val, map_mul, map_mul,
      map_zpow₀, hπ₀, hk, ← WithZero.exp_zsmul, ← WithZero.exp_add, ← WithZero.exp_add]
    congr 1
    rw [smul_eq_mul]
    ring
  have ha : a = π₀ ^ (-k - 1) * (π₀ * u) := by
    rw [hu_def, mul_left_comm π₀ a, mul_left_comm _ a, ← zpow_one_add, ← zpow_add,
      show -k - 1 + (1 + k) = 0 by ring, zpow_zero, mul_one]
  rw [ha]
  exact mul_mem (zpow_mem (h π₀ hπ₀) _) (h _ hu)

end Uniformizers

section Approximation

variable {A : Type v} [CommGroup A]

/-- The subgroup of units `y` with `T π y ^ P = 1`. -/
def approxKernel (T : SteinbergSymbol F A) (π : Fˣ) (P : ℕ) : Subgroup Fˣ :=
  ((powMonoidHom P).comp (rightHom T π)).ker

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem mem_approxKernel {T : SteinbergSymbol F A} {π : Fˣ} {P : ℕ} {y : Fˣ} :
    y ∈ approxKernel T π P ↔ T π y ^ P = 1 := by
  simp [approxKernel, MonoidHom.mem_ker]

omit [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
theorem approxKernel_mono {T : SteinbergSymbol F A} {π : Fˣ} {d P : ℕ} (h : d ∣ P) :
    approxKernel T π d ≤ approxKernel T π P := by
  intro y hy
  obtain ⟨c, rfl⟩ := h
  rw [mem_approxKernel] at hy ⊢
  rw [pow_mul, hy, one_pow]

/-- A Teichmüller unit pairs trivially with `U_1`, since `U_1` consists of `(q - 1)`-th
powers. -/
theorem symbol_teichmuller_unitLevel_one (T : SteinbergSymbol F A) {η : Fˣ}
    (hη : η ^ (Nat.card 𝓀[F] - 1) = 1) {y : Fˣ} (hy : y ∈ unitLevel F 1) : T η y = 1 := by
  obtain ⟨w, -, rfl⟩ := mem_powLevel.mp
    (unitLevel_le_powLevel_of_residue card_residue_sub_one_ne_zero le_rfl hy)
  rw [symbol_pow_right, ← symbol_pow_left, hη, symbol_one_left]

theorem valuation_neg_teichmuller_le {η : Fˣ} (hη : η ^ (Nat.card 𝓀[F] - 1) = 1) :
    ν (-(η : F)) ≤ 1 := by
  rw [Valuation.map_neg, valuation_teichmuller hη]

/-- Milnor's Lemma A.9: `T (π, (1 - π ^ n η) ^ n) = 1` for a Teichmüller unit `η`. -/
theorem symbol_oneAddUnit_pow_eq_one (T : SteinbergSymbol F A) {π : Fˣ}
    (hπ : IsUniformizer F π) {n : ℕ} (hn : 1 ≤ n) {η : Fˣ}
    (hη : η ^ (Nat.card 𝓀[F] - 1) = 1) :
    T π (oneAddUnit hπ hn (-(η : F)) (valuation_neg_teichmuller_le hη)) ^ n = 1 := by
  set y := oneAddUnit hπ hn (-(η : F)) (valuation_neg_teichmuller_le hη)
  have hy1 : y ∈ unitLevel F 1 := unitLevel_antitone hn (oneAddUnit_mem hπ hn _ _)
  rw [← symbol_pow_left]
  have hsplit : π ^ n = (π ^ n * η) * η⁻¹ := by group
  have hst : T (π ^ n * η) y = 1 := by
    apply T.steinberg
    rw [oneAddUnit_coe, Units.val_mul, Units.val_pow_eq_pow_val]
    ring
  rw [hsplit, T.map_mul_left, hst, one_mul, symbol_inv_left,
    symbol_teichmuller_unitLevel_one T hη hy1, inv_one]

/-- The direct representatives of Milnor's Case 1 of Lemma A.6: if `i = d * i₁` with `i₁`
prime to `p`, then `U_i` is covered modulo `U_(i+1)` by units `y` with `T π y ^ d = 1`.
An element of grade zero lies in `U_(i+1)` and is represented by `y = 1`; an element of
nonzero grade is represented by a power `(1 - π ^ i η) ^ i₁` with `η` a Teichmüller unit. -/
theorem unitLevel_le_approxKernel_sup_of_mul (T : SteinbergSymbol F A) {π : Fˣ}
    (hπ : IsUniformizer F π) {i d i₁ : ℕ} (hi : 1 ≤ i) (hdi : d * i₁ = i)
    (hi₁ : (i₁ : 𝓀[F]) ≠ 0) :
    unitLevel F i ≤ approxKernel T π d ⊔ unitLevel F (i + 1) := by
  intro x hx
  by_cases hr : grade F π i x = 0
  · exact Subgroup.mem_sup_right ((grade_eq_zero_iff hπ hx).mp hr)
  obtain ⟨η, hη, hηr⟩ := exists_teichmuller (-(grade F π i x / (i₁ : 𝓀[F])))
    (neg_ne_zero.mpr (div_ne_zero hr hi₁))
  set y₀ := oneAddUnit hπ hi (-(η : F)) (valuation_neg_teichmuller_le hη)
  have hy₀ : y₀ ∈ unitLevel F i := oneAddUnit_mem hπ hi _ _
  refine mem_sup_of_div_mem (y := y₀ ^ i₁) ?_ ?_
  · rw [mem_approxKernel, symbol_pow_right, ← pow_mul, mul_comm, hdi]
    exact symbol_oneAddUnit_pow_eq_one T hπ hi hη
  · apply div_mem_unitLevel_succ_of_grade_eq hπ hi hx (pow_mem_unitLevel hy₀ _)
    rw [grade_pow hπ hi hy₀, grade_oneAddUnit, fieldResidue_neg (valuation_teichmuller hη).le,
      hηr, neg_neg, mul_div_cancel₀ _ hi₁]

theorem charP_residue_of_prime {p : ℕ} (hp : p.Prime) (hpk : (p : 𝓀[F]) = 0) :
    CharP 𝓀[F] p :=
  (CharP.charP_iff_prime_eq_zero hp).mpr hpk

theorem natCast_residue_eq_zero_of_natCast_eq_zero {p : ℕ} (hpF : (p : F) = 0) :
    (p : 𝓀[F]) = 0 := by
  rw [← fieldResidue_natCast, hpF]
  exact fieldResidue_of_lt_one (by rw [map_zero]; exact zero_lt_one)

/-- Lemma A.6 in characteristic `p`: every level is covered modulo the next one by the kernel of
`T π`. -/
theorem unitLevel_le_approxKernel_sup_of_natCast_eq_zero (T : SteinbergSymbol F A) {π : Fˣ}
    (hπ : IsUniformizer F π) {p : ℕ} (hp : p.Prime) (hpF : (p : F) = 0) {i : ℕ} (hi : 1 ≤ i) :
    unitLevel F i ≤ approxKernel T π 1 ⊔ unitLevel F (i + 1) := by
  have hchar : CharP 𝓀[F] p :=
    charP_residue_of_prime hp (natCast_residue_eq_zero_of_natCast_eq_zero hpF)
  have : Fact p.Prime := ⟨hp⟩
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  by_cases hpi : p ∣ i
  · obtain ⟨j, rfl⟩ := hpi
    have hj : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hi; omega
      · exact h
    have hjlt : j < p * j := by
      have := hp.one_lt
      nlinarith
    intro x hx
    obtain ⟨γ, hγ⟩ := Finite.surjective_of_injective (frobenius_inj 𝓀[F] p)
      (grade F π (p * j) x)
    rw [frobenius_def] at hγ
    obtain ⟨w, hw, hwg⟩ := exists_grade_eq hπ hj γ
    obtain ⟨hwp, hwpg⟩ := pow_prime_grade_of_natCast_eq_zero hp hpF hπ hj hw
    obtain ⟨s, hs, w', hw', rfl⟩ := Subgroup.mem_sup.mp (ih j hjlt hj hw)
    have h1 : x / (s * w') ^ p ∈ unitLevel F (p * j + 1) :=
      div_mem_unitLevel_succ_of_grade_eq hπ hi hx hwp (by rw [hwpg, hwg, hγ])
    have h2 : w' ^ p ∈ unitLevel F (p * j + 1) := by
      refine unitLevel_antitone ?_
        (pow_prime_grade_of_natCast_eq_zero hp hpF hπ (by omega) hw').1
      have := hp.one_lt
      nlinarith
    refine Subgroup.mem_sup.mpr ⟨s ^ p, pow_mem hs p, w' ^ p * (x / (s * w') ^ p),
      mul_mem h2 h1, ?_⟩
    rw [mul_pow, ← mul_assoc, mul_div_cancel]
  · exact unitLevel_le_approxKernel_sup_of_mul T hπ hi (one_mul i)
      (by rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[F] p])

/-- Lemma A.6 in characteristic zero, with exponent `p ^ K` for `p * e < p ^ K`. -/
theorem unitLevel_le_approxKernel_sup_of_natCast_ne_zero (T : SteinbergSymbol F A) {π : Fˣ}
    (hπ : IsUniformizer F π) {p : ℕ} (hp : p.Prime) (hpk : (p : 𝓀[F]) = 0) {e K : ℕ}
    (he1 : 1 ≤ e) (he : ν (p : F) = WithZero.exp (-(e : ℤ))) (hK : p * e < p ^ K) {i : ℕ}
    (hi : 1 ≤ i) :
    unitLevel F i ≤ approxKernel T π (p ^ K) ⊔ unitLevel F (i + 1) := by
  have hchar : CharP 𝓀[F] p := charP_residue_of_prime hp hpk
  have hp1 := hp.one_lt
  induction i using Nat.strong_induction_on with
  | _ i ih =>
  by_cases hbig : p * e < (p - 1) * i
  · have hpe : (p - 1) * e + e = p * e := by
      rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left e hp.pos)]
    have hei : e < i := by
      by_contra h
      have : (p - 1) * i ≤ (p - 1) * e := Nat.mul_le_mul_left _ (by omega)
      omega
    set j := i - e with hj_def
    have hij : i = j + e := by omega
    have hje : e < (p - 1) * j := by
      have hmul : (p - 1) * j + (p - 1) * e = (p - 1) * i := by rw [← Nat.mul_add, ← hij]
      omega
    have hj1 : 1 ≤ j := by
      rcases Nat.eq_zero_or_pos j with h | h
      · rw [h, mul_zero] at hje; omega
      · exact h
    intro x hx
    rw [hij] at hx
    obtain ⟨w, hw, rfl⟩ := mem_powLevel.mp (unitLevel_add_le_powLevel hp he hj1 hje hx)
    obtain ⟨s, hs, w', hw', rfl⟩ := Subgroup.mem_sup.mp (ih j (by omega) hj1 hw)
    have hLp : j + 1 + e ≤ p * (j + 1) := by
      have h1 : p * (j + 1) = (p - 1) * (j + 1) + (j + 1) := by
        rw [Nat.sub_one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ hp.pos)]
      have h2 : (p - 1) * j ≤ (p - 1) * (j + 1) := Nat.mul_le_mul_left _ (Nat.le_succ j)
      omega
    have h2 : w' ^ p ∈ unitLevel F (i + 1) := by
      have := (pow_prime_mem_unitLevel_and_grade hp hπ (by omega) (Nat.le_add_right (j + 1) e)
        hLp (by rw [he, Nat.add_sub_cancel_left]) hw').1
      rwa [show j + 1 + e = i + 1 by omega] at this
    rw [mul_pow]
    exact Subgroup.mul_mem_sup (pow_mem (approxKernel_mono (dvd_refl _) hs) p) h2
  · obtain ⟨v, i₁, hi₁, hvi⟩ := Nat.exists_eq_pow_mul_and_not_dvd (by omega : i ≠ 0) p hp.ne_one
    have hi₁' : (i₁ : 𝓀[F]) ≠ 0 := by rwa [ne_eq, CharP.cast_eq_zero_iff 𝓀[F] p]
    have hvK : v < K := by
      have hi₁pos : 1 ≤ i₁ := by
        rcases Nat.eq_zero_or_pos i₁ with h | h
        · exact absurd (h ▸ dvd_zero p) hi₁
        · exact h
      have h1 : p ^ v ≤ i := by
        rw [hvi]; exact Nat.le_mul_of_pos_right _ hi₁pos
      have h2 : i ≤ (p - 1) * i := Nat.le_mul_of_pos_left i (by omega)
      have h3 : p ^ v < p ^ K := by omega
      exact (Nat.pow_lt_pow_iff_right hp.one_lt).mp h3
    exact (unitLevel_le_approxKernel_sup_of_mul T hπ hi hvi.symm hi₁').trans
      (sup_le_sup_right (approxKernel_mono (pow_dvd_pow p hvK.le)) _)

/-- The residue characteristic. -/
abbrev residueChar (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] : ℕ :=
  ringChar 𝓀[F]

theorem residueChar_prime : (residueChar F).Prime :=
  CharP.char_is_prime 𝓀[F] _

theorem natCast_residueChar_residue : (residueChar F : 𝓀[F]) = 0 :=
  CharP.cast_eq_zero 𝓀[F] _

/-- In characteristic zero, the normalized order `e ≥ 1` of the residue characteristic. -/
theorem exists_valuation_residueChar (h : (residueChar F : F) ≠ 0) :
    ∃ e : ℕ, 1 ≤ e ∧ ν (residueChar F : F) = WithZero.exp (-(e : ℤ)) := by
  set p := residueChar F
  have hne : ν (p : F) ≠ 0 := (Valuation.ne_zero_iff ν).mpr h
  have hlt : ν (p : F) < 1 := by
    rw [← fieldResidue_eq_zero_iff (valuation_natCast_le_one ν p), fieldResidue_natCast]
    exact natCast_residueChar_residue
  have hlog : WithZero.log (ν (p : F)) < 0 := by
    rw [← WithZero.exp_log hne] at hlt
    exact WithZero.exp_lt_one_iff.mp hlt
  refine ⟨(-WithZero.log (ν (p : F))).toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg (by omega), neg_neg, WithZero.exp_log hne]

/-- Lemma A.6, uniformly in the symbol: there is a power `P = p ^ K` of the residue
characteristic such that `U_1 ≤ approxKernel T π P ⊔ U_M` for every Steinberg symbol `T`, every
uniformizer `π` and every `M`. -/
theorem exists_approxExponent :
    ∃ K : ℕ, ∀ (A : Type w) [CommGroup A] (T : SteinbergSymbol F A) (π : Fˣ),
      IsUniformizer F π → ∀ M : ℕ,
        unitLevel F 1 ≤ approxKernel T π (residueChar F ^ K) ⊔ unitLevel F M := by
  have hp := residueChar_prime (F := F)
  set p := residueChar F
  by_cases hpF : (p : F) = 0
  · refine ⟨0, fun A _ T π hπ M => ?_⟩
    rw [pow_zero]
    rcases Nat.lt_or_ge M 1 with hM | hM
    · exact (unitLevel_antitone (by omega)).trans le_sup_right
    · exact unitLevel_le_sup_of_step (fun j hj =>
        unitLevel_le_approxKernel_sup_of_natCast_eq_zero T hπ hp hpF hj) hM
  · obtain ⟨e, he1, he⟩ := exists_valuation_residueChar hpF
    refine ⟨e + 1, fun A _ T π hπ M => ?_⟩
    have hK : p * e < p ^ (e + 1) := by
      rw [pow_succ, mul_comm (p ^ e)]
      exact Nat.mul_lt_mul_of_pos_left (Nat.lt_pow_self hp.one_lt) hp.pos
    rcases Nat.lt_or_ge M 1 with hM | hM
    · exact (unitLevel_antitone (by omega)).trans le_sup_right
    · exact unitLevel_le_sup_of_step (fun j hj =>
        unitLevel_le_approxKernel_sup_of_natCast_ne_zero T hπ hp natCast_residueChar_residue
          he1 he hK hj) hM

/-- Closing the approximation for a closed subgroup. -/
theorem unitLevel_one_le_of_isClosed {S : Subgroup Fˣ} (hS : IsClosed (S : Set Fˣ))
    (h : ∀ M, unitLevel F 1 ≤ S ⊔ unitLevel F M) : unitLevel F 1 ≤ S := by
  intro x hx
  rw [← SetLike.mem_coe, ← hS.closure_eq, mem_closure_iff_nhds]
  intro W hW
  have hW' : (fun u : Fˣ => x * u) ⁻¹' W ∈ 𝓝 (1 : Fˣ) :=
    (continuous_const.mul continuous_id).continuousAt.preimage_mem_nhds (by simpa using hW)
  obtain ⟨M, -, hM⟩ := exists_unitLevel_subset_of_mem_nhds hW'
  obtain ⟨s, hs, t, ht, rfl⟩ := Subgroup.mem_sup.mp (h M hx)
  refine ⟨s, ?_, hs⟩
  have := hM ((unitLevel F M).inv_mem ht)
  simpa using this

/-- Closing the approximation when some deep level lies in the subgroup. -/
theorem unitLevel_one_le_of_unitLevel_le {S : Subgroup Fˣ} {M : ℕ}
    (h : unitLevel F 1 ≤ S ⊔ unitLevel F M) (hM : unitLevel F M ≤ S) : unitLevel F 1 ≤ S :=
  h.trans (sup_le le_rfl hM)

/-- If `T π` kills `U_1` up to `P`-th powers for every uniformizer `π`, then `T a u ^ P = 1`
for all `a` and all `u ∈ U_1`. -/
theorem symbol_pow_eq_one_of_forall_isUniformizer (T : SteinbergSymbol F A) {P : ℕ}
    (h : ∀ π : Fˣ, IsUniformizer F π → unitLevel F 1 ≤ approxKernel T π P) (a : Fˣ) {x : Fˣ}
    (hx : x ∈ unitLevel F 1) : T a x ^ P = 1 := by
  let H : Subgroup Fˣ := ((powMonoidHom P).comp (leftHom T x)).ker
  have hH : a ∈ H := mem_of_forall_isUniformizer (fun π hπ => by
    have := mem_approxKernel.mp (h π hπ hx)
    simpa [H, MonoidHom.mem_ker] using this) a
  simpa [H, MonoidHom.mem_ker] using hH

/-- Corollary A.7 of Milnor for continuous symbols: with `P` from `exists_approxExponent`,
`T a u ^ P = 1` for all `a` and all `u ∈ U_1`. -/
theorem symbol_pow_eq_one_of_continuous [TopologicalSpace A] [ContinuousMul A] [T1Space A]
    (T : SteinbergSymbol F A) (hT : Continuous fun q : Fˣ × Fˣ => T q.1 q.2) {P : ℕ}
    (hP : ∀ π : Fˣ, IsUniformizer F π → ∀ M : ℕ,
      unitLevel F 1 ≤ approxKernel T π P ⊔ unitLevel F M)
    (a : Fˣ) {x : Fˣ} (hx : x ∈ unitLevel F 1) : T a x ^ P = 1 := by
  refine symbol_pow_eq_one_of_forall_isUniformizer T (fun π hπ => ?_) a hx
  refine unitLevel_one_le_of_isClosed ?_ (hP π hπ)
  have hc : Continuous fun y : Fˣ => T π y ^ P :=
    (hT.comp (continuous_const.prodMk continuous_id)).pow P
  have : (approxKernel T π P : Set Fˣ) = (fun y : Fˣ => T π y ^ P) ⁻¹' {1} := by
    ext y
    exact mem_approxKernel
  rw [this]
  exact isClosed_singleton.preimage hc

/-- The same conclusion for a symbol whose values have an exponent `N` with `N ≠ 0` in `F`. -/
theorem symbol_pow_eq_one_of_exponent (T : SteinbergSymbol F A) {N : ℕ} (hN : (N : F) ≠ 0)
    (hTN : ∀ a b : Fˣ, T a b ^ N = 1) {P : ℕ}
    (hP : ∀ π : Fˣ, IsUniformizer F π → ∀ M : ℕ,
      unitLevel F 1 ≤ approxKernel T π P ⊔ unitLevel F M)
    (a : Fˣ) {x : Fˣ} (hx : x ∈ unitLevel F 1) : T a x ^ P = 1 := by
  refine symbol_pow_eq_one_of_forall_isUniformizer T (fun π hπ => ?_) a hx
  obtain ⟨M, -, hM⟩ := exists_unitLevel_subset_pow hN 1
  refine unitLevel_one_le_of_unitLevel_le (hP π hπ M) (fun y hy => ?_)
  obtain ⟨w, -, rfl⟩ := hM y hy
  rw [mem_approxKernel, symbol_pow_right, hTN, one_pow]

end Approximation

end Langlands.KTheory.MooreSymbol

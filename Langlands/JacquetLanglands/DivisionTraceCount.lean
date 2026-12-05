import Langlands.JacquetLanglands.Statements
import Langlands.JacquetLanglands.JacquetLanglandsMatchingTraceStatement
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceTraceLocalization
import Langlands.JacquetLanglands.DivisionRegularTransfer
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.DivisionMatchingIntegralProof
import Langlands.JacquetLanglands.HarrisTransfer

/-! # Counting division representations with a matching trace identity at one place

At one place where `D` is a division algebra, let a finite family of irreducible admissible
representations of `Dˣ` contain a designated term `k₀`. If the sum of their characters equals,
on matching elliptic tests, `(-1)^(n-1)` times the sum of the characters of at most one generic
representation of `GL_n(F)` with unitary central character, then, assuming the local
Jacquet–Langlands correspondence (`JacquetLanglandsCharZeroStatement`), the family consists of
the single term `k₀`, which is equivalent to the Jacquet–Langlands partner of a
square-integrable representation. See the paired Markdown. -/

noncomputable section

namespace Langlands.JacquetLanglands

open Classification HarmonicAnalysis MeasureTheory
open Langlands.BaseChange (IsEllipticSupported ordinaryRegularSemisimpleCharacterValues_charZero)

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

section Grouping

omit [CharZero F] [TopologicalSpace D] in
/-- Equivalent finite-dimensional representations have the same trace at every element. -/
theorem trace_eq_of_equiv {V W : Type} [AddCommGroup V] [Module ℂ V] [AddCommGroup W]
    [Module ℂ W] [FiniteDimensional ℂ V] [FiniteDimensional ℂ W]
    {ρ : Representation ℂ Dˣ V} {σ : Representation ℂ Dˣ W} (e : ρ.Equiv σ) (g : Dˣ) :
    LinearMap.trace ℂ W (σ g) = LinearMap.trace ℂ V (ρ g) := by
  rw [← e.conj_apply_self g, LinearMap.trace_conj']

open Classical in
/-- **Grouping.** If a linear combination of the traces of a finite family of irreducible
finite-dimensional representations of `Dˣ` vanishes at the elements corresponding to regular
elliptic elements, the coefficients of each equivalence class add up to zero. -/
theorem sum_class_eq_zero_of_traceSum {n : ℕ} (hn : Module.finrank F D = n ^ 2)
    {T : Type} [Fintype T] (τ : T → SmoothRep.{0, 0, 0} ℂ Dˣ)
    [∀ x, FiniteDimensional ℂ (τ x)] (hirr : ∀ x, (τ x).representation.IsIrreducible)
    (a : T → ℂ)
    (h : ∀ (g : GeneralLinear n F) (g' : Dˣ), Corresponds F D g g' →
      ∑ x, a x * LinearMap.trace ℂ (τ x) ((τ x).representation g') = 0)
    (x₀ : T) :
    ∑ x ∈ Finset.univ.filter
        (fun x => Nonempty ((τ x).representation.Equiv (τ x₀).representation)), a x = 0 := by
  classical
  let s : Setoid T :=
    { r := fun x y => Nonempty ((τ x).representation.Equiv (τ y).representation)
      iseqv := ⟨fun x => ⟨Representation.Equiv.refl _⟩, fun ⟨e⟩ => ⟨e.symm⟩,
        fun ⟨e⟩ ⟨e'⟩ => ⟨e.trans e'⟩⟩ }
  let Q := Quotient s
  let : Fintype Q := Fintype.ofFinite Q
  let rep : Q → T := fun q => q.out
  have hrep : ∀ x : T, Nonempty ((τ x).representation.Equiv (τ (rep ⟦x⟧)).representation) :=
    fun x => Quotient.mk_out (s := s) x |> fun h => (s.symm h)
  let c : Q → ℂ := fun q => ∑ x ∈ Finset.univ.filter (fun x => (⟦x⟧ : Q) = q), a x
  have hne : Pairwise fun q q' : Q =>
      ¬ Nonempty ((τ (rep q)).representation.Equiv (τ (rep q')).representation) := by
    intro q q' hqq' he
    apply hqq'
    rw [← Quotient.out_eq q, ← Quotient.out_eq q']
    exact Quotient.sound he
  have hc : c = 0 := by
    apply coeff_eq_zero_of_traceSum_corresponds F D hn (fun q => τ (rep q))
      (fun q => hirr (rep q)) hne c
    intro g g' hgg'
    rw [← h g g' hgg']
    rw [← Finset.sum_fiberwise Finset.univ (fun x => (⟦x⟧ : Q))
      (fun x => a x * LinearMap.trace ℂ (τ x) ((τ x).representation g'))]
    refine Finset.sum_congr rfl fun q _ => ?_
    rw [Finset.sum_mul]
    refine Finset.sum_congr rfl fun x hx => ?_
    have hxq : (⟦x⟧ : Q) = q := (Finset.mem_filter.mp hx).2
    obtain ⟨e⟩ := hrep x
    rw [hxq] at e
    rw [trace_eq_of_equiv e g']
  have h₀ := congrFun hc ⟦x₀⟧
  refine (Finset.sum_congr ?_ fun _ _ => rfl).trans h₀
  ext x
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact ⟨fun he => Quotient.sound he, fun he => Quotient.exact he⟩

end Grouping

/-- A generic representation of `GL_{r+1}(F)` with a unitary central character and a nonzero
character value at a regular elliptic element is square-integrable. -/
private theorem isSquareIntegrable_of_generic_elliptic_value'
    {r : ℕ} (ψ : UnitaryAdditiveCharacter F)
    (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F))
    (hπ : Whittaker.IsGeneric ψ r π.representation)
    (c : UnitaryCentralCharacter π.representation)
    {g : GeneralLinear (r + 1) F} (hg : IsRegularElliptic g) {a : ℂ} (ha : a ≠ 0) :
    haveI := generalLinear_t2Space F (r + 1)
    haveI := generalLinear_locallyCompactSpace F (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F (r + 1)
    HasCharacterValue π.representation hπ.2.1 g a → IsSquareIntegrable π.representation := by
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  intro hval
  let L := LocalFieldData.ofInstances F
  let p := ringChar L.ResidueField
  let : Fact p.Prime := ⟨L.residueCharacteristic_prime⟩
  let : CharP L.ResidueField p := ⟨ringChar.spec L.ResidueField⟩
  let K := L.toPadicField p
  let T := L.toPadicTopologicalData p
  have hSQ : T.IsEssentiallySquareIntegrable π.representation := by
    by_contra h
    have hzero := padicGenericEllipticCharacterVanishing.{0, 0} p K T r ψ
      π π.representation hπ h g hg
    exact ha (hval.unique hzero)
  let := hπ.1
  let : Nontrivial π := IsSimpleModule.nontrivial
    (MonoidAlgebra ℂ (GeneralLinear (r + 1) F)) π.representation.asModule
  exact isSquareIntegrable_of_essential_of_unitaryCentralCharacter T (Nat.succ_pos r) hSQ c

/-- **One division term.** Let `σ` be a finite family of irreducible admissible
representations of `Dˣ`, containing `σ k₀`, and `π` a family of at most one generic
representation of `GL_{r+1}(F)` with unitary central character. If on all matching pairs of an
elliptic test `f` and a regular test `f'` the sum of the characters of `σ` at `f'` is
`(-1)^r` times the sum of the characters of `π` at `f`, then `σ k₀` is the only term, and some
`π l` is square-integrable with Jacquet–Langlands partner equivalent to `σ k₀`. Assumes the
local correspondence (`JacquetLanglandsCharZeroStatement`). -/
theorem exists_jacquetLanglandsPartner_of_matching_trace_sum
    (hJL : JacquetLanglandsCharZeroStatement.{0, 0, 0})
    {r : ℕ} (hn : Module.finrank F D = (r + 1) ^ 2)
    {K : Type} [Fintype K] (σ : K → SmoothRep.{0, 0, 0} ℂ Dˣ)
    (hσ : ∀ k, IsAdmissible (σ k).representation)
    (hσirr : ∀ k, (σ k).representation.IsIrreducible)
    {L : Type} [Fintype L] [Subsingleton L]
    (π : L → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F))
    (ψ : UnitaryAdditiveCharacter F) (hπ : ∀ l, Whittaker.IsGeneric ψ r (π l).representation)
    (ω : ∀ l, UnitaryCentralCharacter (π l).representation) (k₀ : K) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    letI : BorelSpace Dˣ := ⟨rfl⟩
    letI := JacquetLanglands.isTopologicalRing F D
    letI := generalLinear_t2Space F (r + 1)
    letI := generalLinear_locallyCompactSpace F (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F (r + 1)
    letI := units_isTopologicalGroup F D
    letI := units_t2Space F D
    letI := units_locallyCompactSpace F D
    letI := units_totallyDisconnectedSpace F D
    ∀ (μ : Measure (GeneralLinear (r + 1) F)) [μ.IsHaarMeasure] (μ' : Measure Dˣ)
      [μ'.IsHaarMeasure],
      (∀ (f : SchwartzBruhat (GeneralLinear (r + 1) F)) (f' : SchwartzBruhat Dˣ),
        IsEllipticSupported (f : GeneralLinear (r + 1) F → ℂ) →
        IsDivisionRegularSupported F D (f' : Dˣ → ℂ) →
        AreMatching μ μ' (f : GeneralLinear (r + 1) F → ℂ) (f' : Dˣ → ℂ) →
        ∑ k, Character.distribution μ' (σ k).representation (hσ k) f' =
          (-1) ^ r * ∑ l, Character.distribution μ (π l).representation (hπ l).2.1 f) →
      (∀ k, k = k₀) ∧ ∃ (l : L) (B : SmoothRep.{0, 0, 0} ℂ Dˣ),
        IsSquareIntegrable (π l).representation ∧
        IsJacquetLanglandsSmoothPair F D (r + 1) (π l) B ∧
        Nonempty ((σ k₀).representation.Equiv B.representation) := by
  classical
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  intro μ _ μ' _ hid
  have hfin : ∀ k, FiniteDimensional ℂ (σ k) := fun k =>
    irreducibleDivisionUnitsFiniteDimensional F D (σ k).representation (hσ k).1 (hσirr k)
  -- the trivial representation of `GL_{r+1}(F)`, used to carry tests when `L` is empty
  let triv : SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F) :=
    SmoothRep.of (Representation.trivial ℂ (GeneralLinear (r + 1) F) ℂ)
      (isAdmissible_trivial (GeneralLinear (r + 1) F)).1
  have htriv : IsAdmissible triv.representation := isAdmissible_trivial _
  -- the pointwise identity at corresponding regular elements
  have hpt : ∀ (y : GeneralLinear (r + 1) F) (y' : Dˣ), Corresponds F D y y' →
      ∀ (b : L → ℂ), (∀ l, HasCharacterValue (π l).representation (hπ l).2.1 y (b l)) →
      ∑ k, LinearMap.trace ℂ (σ k) ((σ k).representation y') = (-1) ^ r * ∑ l, b l := by
    intro y y' hyy' b hb
    have hc (k : K) : HasCharacterValue (σ k).representation (hσ k) y'
        (LinearMap.trace ℂ (σ k) ((σ k).representation y')) :=
      hasCharacterValue_trace (σ k).representation (hσ k) y'
    rcases isEmpty_or_nonempty L with hL | ⟨⟨l₀⟩⟩
    · have ht : HasCharacterValue triv.representation htriv y
          (LinearMap.trace ℂ triv (triv.representation y)) :=
        hasCharacterValue_trace triv.representation htriv y
      obtain ⟨f, f', hf, hf', hm, -, hcEval⟩ := exists_matching_tests_for_character_values
        divisionRegularTransfer divisionMatchingIntegral hn hyy' triv htriv σ hσ ht hc μ μ'
      have := hid f f' hf hf' hm
      simp only [Finset.univ_eq_empty, Finset.sum_empty, mul_zero, hcEval] at this ⊢
      exact this
    · obtain ⟨f, f', hf, hf', hm, haEval, hcEval⟩ := exists_matching_tests_for_character_values
        divisionRegularTransfer divisionMatchingIntegral hn hyy' (π l₀) (hπ l₀).2.1 σ hσ
          (hb l₀) hc μ μ'
      have := hid f f' hf hf' hm
      simp only [hcEval] at this
      rw [this]
      congr 1
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [Subsingleton.elim l l₀, haEval]
  -- the regular elliptic character values of `π`
  have hval : ∀ (y : GeneralLinear (r + 1) F), IsRegularElliptic y → ∀ l, ∃ b : ℂ,
      HasCharacterValue (π l).representation (hπ l).2.1 y b := fun y hy l =>
    ordinaryRegularSemisimpleCharacterValues_charZero F (r + 1) (π l).representation (hπ l).2.1
      (hπ l).1 y hy.1
  -- the family `σ` together with one more representation `B` with weight `-m`
  have hcount : ∀ (B : SmoothRep.{0, 0, 0} ℂ Dˣ) [FiniteDimensional ℂ B],
      B.representation.IsIrreducible → ∀ m : ℕ,
      (∀ (y : GeneralLinear (r + 1) F) (y' : Dˣ), Corresponds F D y y' →
        ∑ k, LinearMap.trace ℂ (σ k) ((σ k).representation y') =
          m * LinearMap.trace ℂ B (B.representation y')) →
      (∀ k, Nonempty ((σ k).representation.Equiv B.representation)) ∧ Fintype.card K = m := by
    intro B _ hB m hsum
    let τ : Option K → SmoothRep.{0, 0, 0} ℂ Dˣ := fun x => x.elim B σ
    have : ∀ x, FiniteDimensional ℂ (τ x) := fun x => by
      cases x
      · exact inferInstanceAs (FiniteDimensional ℂ B)
      · exact hfin _
    let a : Option K → ℂ := fun x => x.elim (-(m : ℂ)) fun _ => 1
    have hτirr : ∀ x, (τ x).representation.IsIrreducible := fun x => by
      cases x
      · exact hB
      · exact hσirr _
    have h0 : ∀ (g : GeneralLinear (r + 1) F) (g' : Dˣ), Corresponds F D g g' →
        ∑ x, a x * LinearMap.trace ℂ (τ x) ((τ x).representation g') = 0 := by
      intro g g' hgg'
      rw [Fintype.sum_option]
      change -(m : ℂ) * LinearMap.trace ℂ B (B.representation g') +
        ∑ k, 1 * LinearMap.trace ℂ (σ k) ((σ k).representation g') = 0
      simp only [one_mul]
      rw [hsum g g' hgg']
      ring
    have hall : ∀ k, Nonempty ((σ k).representation.Equiv B.representation) := by
      intro k
      by_contra hk
      have hk' : ¬ Nonempty (B.representation.Equiv (σ k).representation) :=
        fun ⟨e⟩ => hk ⟨e.symm⟩
      have hcls := sum_class_eq_zero_of_traceSum hn τ hτirr a h0 (some k)
      rw [Finset.sum_filter, Fintype.sum_option] at hcls
      change ((if Nonempty (B.representation.Equiv (σ k).representation) then -(m : ℂ) else 0) +
        ∑ i, if Nonempty ((σ i).representation.Equiv (σ k).representation) then (1 : ℂ) else 0)
          = 0 at hcls
      simp only [hk', ↓reduceIte, zero_add] at hcls
      rw [Finset.sum_boole] at hcls
      have hmem : k ∈ Finset.univ.filter
          (fun i => Nonempty ((σ i).representation.Equiv (σ k).representation)) :=
        Finset.mem_filter.mpr ⟨Finset.mem_univ k, ⟨Representation.Equiv.refl _⟩⟩
      have hpos := Finset.card_pos.mpr ⟨k, hmem⟩
      have h0' : (Finset.univ.filter
          (fun i => Nonempty ((σ i).representation.Equiv (σ k).representation))).card = 0 := by
        exact_mod_cast hcls
      omega
    refine ⟨hall, ?_⟩
    have hcls := sum_class_eq_zero_of_traceSum hn τ hτirr a h0 none
    rw [Finset.sum_filter, Fintype.sum_option] at hcls
    change ((if Nonempty (B.representation.Equiv B.representation) then -(m : ℂ) else 0) +
      ∑ i, if Nonempty ((σ i).representation.Equiv B.representation) then (1 : ℂ) else 0)
        = 0 at hcls
    have hBB : Nonempty (B.representation.Equiv B.representation) := ⟨Representation.Equiv.refl _⟩
    simp only [hBB, ↓reduceIte] at hcls
    rw [Finset.sum_boole, Finset.filter_true_of_mem (fun i _ => hall i), Finset.card_univ] at hcls
    have hc : ((Fintype.card K : ℕ) : ℂ) = (m : ℂ) := by linear_combination hcls
    exact_mod_cast hc
  -- `L` is not empty
  rcases isEmpty_or_nonempty L with hL | ⟨⟨l⟩⟩
  · exfalso
    have := hfin k₀
    obtain ⟨-, hcard⟩ := hcount (σ k₀) (hσirr k₀) 0 fun y y' hyy' => by
      rw [hpt y y' hyy' (fun _ => 0) (fun l => isEmptyElim l)]
      simp
    exact (Fintype.card_pos_iff.mpr ⟨k₀⟩).ne' hcard
  -- the representation `π l` is square-integrable
  have hsq : IsSquareIntegrable (π l).representation := by
    by_contra hns
    have hzero : ∀ (y : GeneralLinear (r + 1) F), IsRegularElliptic y →
        HasCharacterValue (π l).representation (hπ l).2.1 y 0 := by
      intro y hy
      obtain ⟨b, hb⟩ := hval y hy l
      by_cases hb0 : b = 0
      · exact hb0 ▸ hb
      · exact absurd (isSquareIntegrable_of_generic_elliptic_value' ψ (π l) (hπ l) (ω l) hy
          hb0 hb) hns
    have := hfin k₀
    obtain ⟨-, hcard⟩ := hcount (σ k₀) (hσirr k₀) 0 fun y y' hyy' => by
      rw [hpt y y' hyy' (fun _ => 0) (fun l' => Subsingleton.elim l l' ▸ hzero y hyy'.1)]
      simp
    exact (Fintype.card_pos_iff.mpr ⟨k₀⟩).ne' hcard
  -- its Jacquet–Langlands partner
  obtain ⟨B, hpair⟩ := (hJL F D (r + 1) hn).1.1 (π l) (hπ l).1
    hsq.isEssentiallySquareIntegrable
  have hBfin : FiniteDimensional ℂ B :=
    irreducibleDivisionUnitsFiniteDimensional F D B.representation hpair.isAdmissible_right.1
      hpair.isIrreducible_right
  obtain ⟨hall, hcard⟩ := hcount B hpair.isIrreducible_right 1 fun y y' hyy' => by
    obtain ⟨-, -, -, -, hadm, hadm', hcv⟩ := hpair
    obtain ⟨c, hc, hc'⟩ := hcv y y' hyy'
    have hcB : c = LinearMap.trace ℂ B (B.representation y') :=
      hc'.unique (hasCharacterValue_trace B.representation hadm' y')
    rw [hpt y y' hyy' (fun _ => (-1) ^ (r + 1 - 1) * c) (fun l' => by
      rw [← Subsingleton.elim l l']
      exact hc)]
    simp only [Nat.add_sub_cancel, Nat.cast_one, one_mul, hcB]
    rw [Fintype.sum_subsingleton _ l, ← mul_assoc, ← pow_add, ← two_mul, pow_mul]
    norm_num
  refine ⟨fun k => ?_, l, B, hsq, hpair, hall k₀⟩
  have h1 := Fintype.card_le_one_iff.mp hcard.le
  exact h1 k k₀

end Langlands.JacquetLanglands

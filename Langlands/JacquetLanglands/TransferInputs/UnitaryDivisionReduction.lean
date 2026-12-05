import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.JacquetLanglands.CorrespondenceInputs.RegularEllipticCorrespondence
import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensional
import Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentity
import Langlands.JacquetLanglands.TransferInputs.EllipticNormTransfer
import Langlands.JacquetLanglands.TransferInputs.SteinbergEllipticCharacter
import Langlands.JacquetLanglands.TransferInputs.MultiplicityOne
import Langlands.JacquetLanglands.DivisionTraceIndependence

/-!
# The inverse Jacquet–Langlands transfer from the two-place identity

`unitaryDivisionTransferExistence_of_inputs` proves `UnitaryDivisionTransferExistenceStatement`
from the two-place character identity `DivisionTwoPlaceIdentityStatement`, the elliptic norm
statement `EllipticNormTransferStatement`, the Steinberg character
`SteinbergEllipticCharacterStatement`, and three statements of the Library: elliptic trace
separation, the correspondence of regular elliptic elements and the finite-dimensionality of
irreducible representations of `Dˣ`. This is the argument of Deligne–Kazhdan–Vignéras §B.1.f
(one term with multiplicity one) and §B.1.h (the sign `(-1)^(n-1)`).
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Langlands.Classification

universe u uV uW

section Values

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
  {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- A chosen character value: the value of `ρ` at `g` when it exists, `0` otherwise. -/
def characterValueOrZero (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (g : G) : ℂ :=
  open Classical in
  if h : ∃ c, HasCharacterValue ρ hρ g c then h.choose else 0

theorem characterValueOrZero_eq {ρ : Representation ℂ G V} {hρ : IsAdmissible ρ} {g : G}
    {c : ℂ} (h : HasCharacterValue ρ hρ g c) : characterValueOrZero ρ hρ g = c := by
  unfold characterValueOrZero
  split
  · next hex => exact hex.choose_spec.unique h
  · next hex => exact absurd ⟨c, h⟩ hex

/-- The value of a representation equivalent to the trivial representation on `ℂ` is `1`. -/
theorem hasCharacterValue_one_of_equiv_trivial {W : Type*} [AddCommGroup W] [Module ℂ W]
    (σ : Representation ℂ G W) (hσ : IsAdmissible σ)
    (e : σ.Equiv (Representation.trivial ℂ G ℂ)) (g : G) : HasCharacterValue σ hσ g 1 := by
  have hT : IsAdmissible (Representation.trivial ℂ G ℂ) :=
    isAdmissible_of_finiteDimensional fun _ => ⟨⊤, fun _ => rfl⟩
  refine (hasCharacterValue_iff_of_equivariant σ hσ _ hT e.toLinearEquiv
    (fun g v => LinearMap.congr_fun (e.toIntertwiningMap.isIntertwining' g) v) g 1).2 ?_
  convert hasCharacterValue_trace _ hT g using 1
  rw [show Representation.trivial ℂ G ℂ g = 1 from rfl, LinearMap.trace_one]
  simp

end Values

section Reduction

/-- Sum over the members of the two-place family when there is only one. -/
theorem sum_two_level_eq_single {Q : Type} [Fintype Q] {K : Q → Type} [∀ q, Fintype (K q)]
    (χ : Q → ℂ) (ψ : (q : Q) → K q → ℂ) (m : (q : Q) → K q → ℕ) (q₀ : Q) (k₀ : K q₀)
    (huniq : ∀ (q : Q) (k : K q), (⟨q, k⟩ : (q : Q) × K q) = ⟨q₀, k₀⟩) (hm : m q₀ k₀ = 1) :
    ∑ q, χ q * ∑ k, (m q k : ℂ) * ψ q k = χ q₀ * ψ q₀ k₀ := by
  classical
  calc ∑ q, χ q * ∑ k, (m q k : ℂ) * ψ q k
      = ∑ q, ∑ k, χ q * ((m q k : ℂ) * ψ q k) := by simp_rw [Finset.mul_sum]
    _ = ∑ p : (q : Q) × K q, χ p.1 * ((m p.1 p.2 : ℂ) * ψ p.1 p.2) :=
        (Fintype.sum_sigma fun p : (q : Q) × K q => χ p.1 * ((m p.1 p.2 : ℂ) * ψ p.1 p.2)).symm
    _ = χ q₀ * ((m q₀ k₀ : ℂ) * ψ q₀ k₀) :=
        Fintype.sum_eq_single (⟨q₀, k₀⟩ : (q : Q) × K q) fun p hp =>
          absurd (huniq p.1 p.2) hp
    _ = χ q₀ * ψ q₀ k₀ := by rw [hm, Nat.cast_one, one_mul]

/-- At the auxiliary place, a nonzero constant elliptic character of an irreducible
square-integrable representation equals the Steinberg sign. -/
abbrev AuxiliaryEllipticConstantSign : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F]
    (D : Type) [DivisionRing D] [Algebra F D] [FiniteDimensional F D]
    [Algebra.IsCentral F D] [TopologicalSpace D] [IsModuleTopology F D] (n : ℕ),
    Module.finrank F D = n ^ 2 → 0 < n →
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    ∀ (π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n F)) (hπ : IsSquareIntegrable π.representation),
      π.representation.IsIrreducible → ∀ β : ℂ, β ≠ 0 →
      (∀ g, IsRegularElliptic g → HasCharacterValue π.representation hπ.isAdmissible g β) →
      β = (-1) ^ (n - 1)

/-- The elliptic norm and the sign of the nonzero auxiliary character yield the inverse
transfer from the two-place identity. -/
theorem unitaryDivisionTransferExistence_of_auxiliarySign
    (hG : DivisionTwoPlaceIdentityStatement.{u, uV, uW})
    (hO₁ : EllipticNormTransferStatement.{u, uV, uW})
    (hO₂ : EllipticNormTransferStatement.{0, 0, 0})
    (haux : AuxiliaryEllipticConstantSign)
    (hC : RegularEllipticCorrespondenceStatement.{0})
    (hFD₁ : IrreducibleDivisionUnitsFiniteDimensionalStatement.{u, uW})
    (hFD₂ : IrreducibleDivisionUnitsFiniteDimensionalStatement.{0, 0}) :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn B hirr hadm hω
  obtain ⟨F₂, _, _, _, _, _, D₂, _, _, _, _, _, _, hn₂, π₁, π₂, h₁, h₂, Q, _, τ, hτ, K, _, σ,
    hσ, m, q₀, k₀, hirr₁, hirr₂, hτirr, hσirr, hτne, hσne, hm, ⟨eB⟩, ⟨eσ⟩, hid⟩ :=
    hG F D n hn B hirr hadm hω
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space F₂ n
  have := generalLinear_locallyCompactSpace F₂ n
  have := generalLinear_totallyDisconnectedSpace F₂ n
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  have hnpos : 0 < n := pos_of_finrank_eq_sq hn
  have hτfd : ∀ q, FiniteDimensional ℂ (τ q) :=
    fun q => hFD₁ F D (τ q).representation (τ q).isSmooth (hτirr q)
  have hσfd : ∀ q k, FiniteDimensional ℂ (σ q k) :=
    fun q k => hFD₂ F₂ D₂ (σ q k).representation (σ q k).isSmooth (hσirr q k)
  -- the character functions
  let A : GeneralLinear n F → ℂ := characterValueOrZero π₁.representation h₁.isAdmissible
  let Bv : GeneralLinear n F₂ → ℂ := characterValueOrZero π₂.representation h₂.isAdmissible
  let χ : Q → Dˣ → ℂ := fun q x' => LinearMap.trace ℂ (τ q) ((τ q).representation x')
  let ψ : (q : Q) → K q → D₂ˣ → ℂ :=
    fun q k y' => LinearMap.trace ℂ (σ q k) ((σ q k).representation y')
  have hχ : ∀ q x', HasCharacterValue (τ q).representation (hτ q) x' (χ q x') :=
    fun q x' => hasCharacterValue_trace _ (hτ q) x'
  have hψ : ∀ q k y', HasCharacterValue (σ q k).representation (hσ q k) y' (ψ q k y') :=
    fun q k y' => hasCharacterValue_trace _ (hσ q k) y'
  -- the identity in terms of the character functions
  have hid' : ∀ x x' y y', Corresponds F D x x' → Corresponds F₂ D₂ y y' →
      HasCharacterValue π₁.representation h₁.isAdmissible x (A x) ∧
      HasCharacterValue π₂.representation h₂.isAdmissible y (Bv y) ∧
      A x * Bv y = ∑ q, χ q x' * ∑ k, (m q k : ℂ) * ψ q k y' := by
    intro x x' y y' hx hy
    obtain ⟨a, b, c, d, ha, hb, hc, hd, he⟩ := hid x x' y y' hx hy
    have hA : A x = a := characterValueOrZero_eq ha
    have hB : Bv y = b := characterValueOrZero_eq hb
    have hc' : ∀ q, c q = χ q x' := fun q => (hc q).unique (hχ q x')
    have hd' : ∀ q k, d q k = ψ q k y' := fun q k => (hd q k).unique (hψ q k y')
    refine ⟨hA ▸ ha, hB ▸ hb, ?_⟩
    rw [hA, hB, he]
    simp_rw [hc', hd']
  obtain ⟨y₁', hy₁'⟩ := exists_isRegular F₂ D₂
  obtain ⟨y₁, hy₁⟩ := exists_corresponds_of_finrank F₂ D₂ hn₂ y₁' hy₁'
  obtain ⟨x₁', hx₁'⟩ := exists_isRegular F D
  obtain ⟨x₁, hx₁⟩ := exists_corresponds_of_finrank F D hn x₁' hx₁'
  have hvalA : ∀ x x', Corresponds F D x x' →
      HasCharacterValue π₁.representation h₁.isAdmissible x (A x) :=
    fun x x' hx => (hid' x x' y₁ y₁' hx hy₁).1
  have hvalB : ∀ y y', Corresponds F₂ D₂ y y' →
      HasCharacterValue π₂.representation h₂.isAdmissible y (Bv y) :=
    fun y y' hy => (hid' x₁ x₁' y y' hx₁ hy).2.1
  -- one term with multiplicity one (DKV §B.1.f)
  have hsq := sum_sq_multiplicity_eq_one (Corresponds F D) (Corresponds F₂ D₂) A Bv χ ψ m hm
    q₀ k₀
    (fun c hc => coeff_eq_zero_of_traceSum_corresponds F D hn τ hτirr hτne c hc)
    (fun q c hc => coeff_eq_zero_of_traceSum_corresponds F₂ D₂ hn₂ (σ q) (hσirr q) (hσne q) c hc)
    (fun x x' y y' hx hy => (hid' x x' y y' hx hy).2.2)
    (fun a ha => hO₁ F D n hn π₁ π₁.representation h₁ hirr₁ Q (fun q => τ q)
      (fun q => (τ q).representation) hτ hτirr hτne a fun g g' hg =>
        ⟨A g, fun q => χ q g', hvalA g g' hg, fun q => hχ q g', ha g g' hg⟩)
    (fun q b hb => hO₂ F₂ D₂ n hn₂ π₂ π₂.representation h₂ hirr₂ (K q) (fun k => σ q k)
      (fun k => (σ q k).representation) (hσ q) (hσirr q) (hσne q) b fun g g' hg =>
        ⟨Bv g, fun k => ψ q k g', hvalB g g' hg, fun k => hψ q k g', hb g g' hg⟩)
  obtain ⟨huniq, hm₀⟩ := eq_single_of_sum_sq_multiplicity_eq_one m hm q₀ k₀ hsq
  have hψ₀ : ∀ y', ψ q₀ k₀ y' = 1 := fun y' =>
    (hψ q₀ k₀ y').unique
      (hasCharacterValue_one_of_equiv_trivial (σ q₀ k₀).representation (hσ q₀ k₀) eσ y')
  have hone : ∀ x x' y y', Corresponds F D x x' → Corresponds F₂ D₂ y y' →
      A x * Bv y = χ q₀ x' := by
    intro x x' y y' hx hy
    rw [(hid' x x' y y' hx hy).2.2,
      sum_two_level_eq_single (fun q => χ q x') (fun q k => ψ q k y') m q₀ k₀ huniq hm₀,
      hψ₀, mul_one]
  -- a point where the character of `B` does not vanish
  obtain ⟨x₀, x₀', hx₀, hχ₀⟩ :
      ∃ (x : GeneralLinear n F) (x' : Dˣ), Corresponds F D x x' ∧ χ q₀ x' ≠ 0 := by
    by_contra! hcon
    have := congrFun (coeff_eq_zero_of_traceSum_corresponds F D hn (fun _ : Unit => τ q₀)
      (fun _ => hτirr q₀) (fun i j hij => absurd (Subsingleton.elim i j) hij) (fun _ => 1)
      fun g g' hg => by
        rw [Fintype.sum_unique, one_mul]
        exact hcon g g' hg) ()
    exact one_ne_zero this
  -- the character of `π₂` is constant on the regular elliptic set
  have hA₀ : A x₀ ≠ 0 := by
    intro h0
    apply hχ₀
    rw [← hone x₀ x₀' y₁ y₁' hx₀ hy₁, h0, zero_mul]
  set β : ℂ := χ q₀ x₀' / A x₀ with hβ
  have hBconst : ∀ y : GeneralLinear n F₂, IsRegularElliptic y →
      HasCharacterValue π₂.representation h₂.isAdmissible y β := by
    intro y hy
    obtain ⟨y', hyy'⟩ := hC F₂ D₂ n hn₂ y hy
    have e := hone x₀ x₀' y y' hx₀ hyy'
    have : Bv y = β := by
      rw [hβ, ← e]
      field_simp
    exact this ▸ hvalB y y' hyy'
  have hBsign : β = (-1) ^ (n - 1) :=
    haux F₂ D₂ n hn₂ hnpos π₂ h₂ hirr₂ β (div_ne_zero hχ₀ hA₀) hBconst
  have hsign : ((-1 : ℂ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  -- the Jacquet–Langlands relation
  refine ⟨π₁, hn, hirr₁, h₁.isEssentiallySquareIntegrable, hirr, h₁.isAdmissible, hadm,
    fun g g' hgg' => ⟨χ q₀ g', ?_, ?_⟩⟩
  · have e1 := hone g g' y₁ y₁' hgg' hy₁
    have hBy₁ : Bv y₁ = (-1) ^ (n - 1) := by
      rw [← hBsign]
      exact characterValueOrZero_eq (hBconst y₁ hy₁.1)
    have : A g = (-1) ^ (n - 1) * χ q₀ g' := by
      rw [← e1, hBy₁, mul_comm (A g), ← mul_assoc, hsign, one_mul]
    exact this ▸ hvalA g g' hgg'
  · exact (hasCharacterValue_iff_of_equivariant (τ q₀).representation (hτ q₀) B.representation
      hadm eB.toLinearEquiv
      (fun g v => LinearMap.congr_fun (eB.toIntertwiningMap.isIntertwining' g) v) g' _).1
      (hχ q₀ g')

/-- **The inverse Jacquet–Langlands transfer from its inputs.** The two-place character
identity, the elliptic norm statement (at the given field and at a second field in `Type`), the
Steinberg character, elliptic trace separation, the correspondence of regular elliptic elements
and the finite-dimensionality of irreducible representations of the units of division algebras
imply `UnitaryDivisionTransferExistenceStatement`. -/
theorem unitaryDivisionTransferExistence_of_inputs
    (hG : DivisionTwoPlaceIdentityStatement.{u, uV, uW})
    (hO₁ : EllipticNormTransferStatement.{u, uV, uW})
    (hO₂ : EllipticNormTransferStatement.{0, 0, 0})
    (hS : SteinbergEllipticCharacterStatement.{0, 0})
    (hsep : BaseChange.EllipticDiscreteTraceSeparationStatement.{0, 0, 0, 0})
    (hC : RegularEllipticCorrespondenceStatement.{0})
    (hFD₁ : IrreducibleDivisionUnitsFiniteDimensionalStatement.{u, uW})
    (hFD₂ : IrreducibleDivisionUnitsFiniteDimensionalStatement.{0, 0}) :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  apply unitaryDivisionTransferExistence_of_auxiliarySign hG hO₁ hO₂ ?_ hC hFD₁ hFD₂
  intro F₂ _ _ _ _ _ D₂ _ _ _ _ _ _ n hn₂ hnpos π₂ h₂ hirr₂ β _ hBconst
  have := generalLinear_t2Space F₂ n
  have := generalLinear_locallyCompactSpace F₂ n
  have := generalLinear_totallyDisconnectedSpace F₂ n
  obtain ⟨y₂', hy₂'⟩ := exists_isRegular F₂ D₂
  obtain ⟨y₁, hy₁⟩ := exists_corresponds_of_finrank F₂ D₂ hn₂ y₂' hy₂'
  obtain ⟨St, hSt, hStirr, hStval⟩ := hS F₂ n hnpos
  have hsign : ((-1 : ℂ) ^ (n - 1)) * (-1) ^ (n - 1) = 1 := by
    rw [← mul_pow, neg_one_mul, neg_neg, one_pow]
  let _ : MeasurableSpace (GeneralLinear n F₂) := borel _
  have _ : BorelSpace (GeneralLinear n F₂) := ⟨rfl⟩
  obtain ⟨_, ⟨e⟩⟩ := hsep F₂ n hnpos Measure.haar Unit (fun _ => St) π₂
    (fun _ => St.representation) π₂.representation (fun _ => hSt.isAdmissible) h₂.isAdmissible
    (fun _ => hStirr) hirr₂ (fun _ => hSt.isEssentiallySquareIntegrable)
    h₂.isEssentiallySquareIntegrable (fun _ => β * (-1) ^ (n - 1)) fun f hf => by
      rw [Fintype.sum_unique]
      change Character.distribution Measure.haar π₂.representation h₂.isAdmissible f =
        ((β * (-1) ^ (n - 1)) • Character.distribution Measure.haar St.representation
          hSt.isAdmissible) f
      refine eq_of_hasLocalValue_of_support Measure.haar _ _ f fun g hg => ⟨β, ?_, ?_⟩
      · exact hBconst g (hf g hg) Measure.haar
      · obtain ⟨U, hU, hgU, hval⟩ := hStval g (hf g hg) Measure.haar
        refine ⟨U, hU, hgU, fun f' hf' => ?_⟩
        rw [LinearMap.smul_apply, hval f' hf', smul_eq_mul, ← mul_assoc, mul_assoc β, hsign,
          mul_one]
  have hy₁e : IsRegularElliptic y₁ := hy₁.1
  have h1 := hBconst y₁ hy₁e
  have h2 := (hasCharacterValue_iff_of_equivariant St.representation hSt.isAdmissible
    π₂.representation h₂.isAdmissible e.symm.toLinearEquiv
    (fun g v => LinearMap.congr_fun (e.symm.toIntertwiningMap.isIntertwining' g) v) y₁ _).1
    (hStval y₁ hy₁e)
  exact h1.unique h2

end Reduction

end Langlands.JacquetLanglands

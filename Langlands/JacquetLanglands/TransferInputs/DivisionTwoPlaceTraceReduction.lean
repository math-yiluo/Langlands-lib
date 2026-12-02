import Langlands.JacquetLanglands.CorrespondenceInputs.DivisionUnitsFiniteDimensionalProof
import Langlands.JacquetLanglands.DivisionRegularTransfer
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceTraceIdentity
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceDivisionGlobalizationProof
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceReduction
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceSmallUniverse
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceTraceLocalization

/-! # The two-place character identity from the two-place trace identity -/

noncomputable section

namespace Langlands.JacquetLanglands

open Classification HarmonicAnalysis MeasureTheory
open Langlands.BaseChange (IsEllipticSupported)

universe u uV uW

section Local

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- A finite family of finite-dimensional smooth representations of `Dˣ` acts trivially at
some regular element, and that element corresponds to an element of `GL_n(F)`. -/
theorem exists_corresponds_acting_trivially {n : ℕ} (hn : Module.finrank F D = n ^ 2)
    {I : Type} [Finite I] (τ : I → SmoothRep.{0, 0, 0} ℂ Dˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] :
    ∃ (x : GeneralLinear n F) (x' : Dˣ), Corresponds F D x x' ∧
      ∀ i, (τ i).representation x' = 1 := by
  have := units_isTopologicalGroup F D
  let U : Set Dˣ := ⋂ i, {g | (τ i).representation g = 1}
  have hU : IsOpen U := isOpen_iInter_of_finite fun i =>
    isOpen_setOf_eq_one (τ i).representation (τ i).isSmooth
  have h1 : (1 : Dˣ) ∈ U := Set.mem_iInter.mpr fun i => map_one (τ i).representation
  obtain ⟨x', hx'U, hx'reg⟩ := exists_isRegular_mem F D hU h1
  obtain ⟨x, hx⟩ := exists_corresponds_of_finrank F D hn x' hx'reg
  exact ⟨x, x', hx, Set.mem_iInter.mp hx'U⟩

/-- For a finite family of finite-dimensional smooth representations of `Dˣ`, some matching
pair of tests, with regular elliptic and regular supports, has division traces equal to the
dimensions of the representations. -/
theorem exists_matching_tests_trace_eq_finrank
    (htransfer : DivisionRegularTransferStatement.{0})
    (hintegral : DivisionMatchingIntegralStatement.{0})
    {n : ℕ} (hn : Module.finrank F D = n ^ 2)
    {I : Type} [Finite I] (τ : I → SmoothRep.{0, 0, 0} ℂ Dˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] (hτ : ∀ i, IsAdmissible (τ i).representation) :
    letI : MeasurableSpace (GeneralLinear n F) := borel _
    haveI : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    haveI : BorelSpace Dˣ := ⟨rfl⟩
    haveI := JacquetLanglands.isTopologicalRing F D
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    ∀ (μ : Measure (GeneralLinear n F)) [μ.IsHaarMeasure] (μ' : Measure Dˣ) [μ'.IsHaarMeasure],
      ∃ (f : SchwartzBruhat (GeneralLinear n F)) (f' : SchwartzBruhat Dˣ),
        IsEllipticSupported (f : GeneralLinear n F → ℂ) ∧
          IsDivisionRegularSupported F D (f' : Dˣ → ℂ) ∧
          AreMatching μ μ' (f : GeneralLinear n F → ℂ) (f' : Dˣ → ℂ) ∧
          ∀ i, Character.distribution μ' (τ i).representation (hτ i) f' =
            (Module.finrank ℂ (τ i) : ℂ) := by
  let : MeasurableSpace (GeneralLinear n F) := borel _
  have : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  intro μ _ μ' _
  obtain ⟨x, x', hx, hfix⟩ := exists_corresponds_acting_trivially hn τ
  have hval (i : I) : HasCharacterValue (τ i).representation (hτ i) x'
      (Module.finrank ℂ (τ i) : ℂ) := by
    have h := hasCharacterValue_trace (τ i).representation (hτ i) x'
    rwa [hfix i, LinearMap.trace_one] at h
  choose V hV hx'V hVeval using fun i => hval i μ'
  obtain ⟨f, f', hf, hf', hmatch, -, hs', -, hm'⟩ :=
    exists_normalized_matching_tests htransfer hintegral hn hx isOpen_univ
      (isOpen_iInter_of_finite hV) (Set.mem_univ x) (Set.mem_iInter.2 hx'V) μ μ'
  refine ⟨f, f', hf, hf', hmatch, fun i => ?_⟩
  rw [hVeval i f' (hs'.trans (Set.iInter_subset V i)), hm', mul_one]

end Local

section TwoPlace

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]
  {D : Type} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  {F₂ : Type} [Field F₂] [ValuativeRel F₂] [TopologicalSpace F₂]
  [IsNonarchimedeanLocalField F₂] [CharZero F₂]
  {D₂ : Type} [DivisionRing D₂] [Algebra F₂ D₂] [FiniteDimensional F₂ D₂]
  [Algebra.IsCentral F₂ D₂] [TopologicalSpace D₂] [IsModuleTopology F₂ D₂]

/-- A nonempty finite sum of products of irreducible finite-dimensional division characters
with positive multiplicities does not vanish on all pairs of matching tests. -/
theorem not_forall_matching_trace_sum_eq_zero
    (htransfer : DivisionRegularTransferStatement.{0})
    (hintegral : DivisionMatchingIntegralStatement.{0})
    {r : ℕ} (hn₁ : Module.finrank F D = (r + 1) ^ 2)
    (hn₂ : Module.finrank F₂ D₂ = (r + 1) ^ 2)
    {I : Type} [Fintype I]
    (τ : I → SmoothRep.{0, 0, 0} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
    [∀ i, FiniteDimensional ℂ (τ i)] [∀ i, FiniteDimensional ℂ (σ i)]
    (hτ : ∀ i, IsAdmissible (τ i).representation)
    (hσ : ∀ i, IsAdmissible (σ i).representation)
    (hτirr : ∀ i, (τ i).representation.IsIrreducible)
    (hσirr : ∀ i, (σ i).representation.IsIrreducible)
    (m : I → ℕ) (hm : ∀ i, 0 < m i) (i₀ : I) :
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
    letI : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    letI : BorelSpace Dˣ := ⟨rfl⟩
    letI : MeasurableSpace D₂ˣ := borel _
    letI : BorelSpace D₂ˣ := ⟨rfl⟩
    letI := JacquetLanglands.isTopologicalRing F D
    letI := JacquetLanglands.isTopologicalRing F₂ D₂
    letI := generalLinear_t2Space F (r + 1)
    letI := generalLinear_locallyCompactSpace F (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F (r + 1)
    letI := units_isTopologicalGroup F D
    letI := units_t2Space F D
    letI := units_locallyCompactSpace F D
    letI := units_totallyDisconnectedSpace F D
    letI := generalLinear_t2Space F₂ (r + 1)
    letI := generalLinear_locallyCompactSpace F₂ (r + 1)
    letI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
    letI := units_isTopologicalGroup F₂ D₂
    letI := units_t2Space F₂ D₂
    letI := units_locallyCompactSpace F₂ D₂
    letI := units_totallyDisconnectedSpace F₂ D₂
    ∀ (μ₁ : Measure (GeneralLinear (r + 1) F)) [μ₁.IsHaarMeasure]
      (μ₁' : Measure Dˣ) [μ₁'.IsHaarMeasure]
      (μ₂ : Measure (GeneralLinear (r + 1) F₂)) [μ₂.IsHaarMeasure]
      (μ₂' : Measure D₂ˣ) [μ₂'.IsHaarMeasure],
      ¬ (∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) F)) (f₁' : SchwartzBruhat Dˣ)
        (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
        IsEllipticSupported (f₁ : GeneralLinear (r + 1) F → ℂ) →
        IsDivisionRegularSupported F D (f₁' : Dˣ → ℂ) →
        AreMatching μ₁ μ₁' (f₁ : GeneralLinear (r + 1) F → ℂ) (f₁' : Dˣ → ℂ) →
        IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
        IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
        AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
        ∑ i, Character.distribution μ₁' (τ i).representation (hτ i) f₁' *
          ((m i : ℂ) * Character.distribution μ₂' (σ i).representation (hσ i) f₂') = 0) := by
  let : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
  let : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
  have : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
  let : MeasurableSpace Dˣ := borel _
  have : BorelSpace Dˣ := ⟨rfl⟩
  let : MeasurableSpace D₂ˣ := borel _
  have : BorelSpace D₂ˣ := ⟨rfl⟩
  have := JacquetLanglands.isTopologicalRing F D
  have := JacquetLanglands.isTopologicalRing F₂ D₂
  have := generalLinear_t2Space F (r + 1)
  have := generalLinear_locallyCompactSpace F (r + 1)
  have := generalLinear_totallyDisconnectedSpace F (r + 1)
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space F₂ (r + 1)
  have := generalLinear_locallyCompactSpace F₂ (r + 1)
  have := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
  have := units_isTopologicalGroup F₂ D₂
  have := units_t2Space F₂ D₂
  have := units_locallyCompactSpace F₂ D₂
  have := units_totallyDisconnectedSpace F₂ D₂
  intro μ₁ _ μ₁' _ μ₂ _ μ₂' _ hzero
  obtain ⟨f₁, f₁', hf₁, hf₁', hmatch₁, hval₁⟩ :=
    exists_matching_tests_trace_eq_finrank htransfer hintegral hn₁ τ hτ μ₁ μ₁'
  obtain ⟨f₂, f₂', hf₂, hf₂', hmatch₂, hval₂⟩ :=
    exists_matching_tests_trace_eq_finrank htransfer hintegral hn₂ σ hσ μ₂ μ₂'
  have h := hzero f₁ f₁' f₂ f₂' hf₁ hf₁' hmatch₁ hf₂ hf₂' hmatch₂
  simp only [hval₁, hval₂] at h
  have hnat : ∑ i, Module.finrank ℂ (τ i) * (m i * Module.finrank ℂ (σ i)) = 0 := by
    exact_mod_cast h
  have hterm := (Finset.sum_eq_zero_iff.mp hnat) i₀ (Finset.mem_univ i₀)
  let := hτirr i₀
  let := hσirr i₀
  have : Nontrivial (τ i₀) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) (τ i₀).representation.asModule
  have : Nontrivial (σ i₀) :=
    IsSimpleModule.nontrivial (MonoidAlgebra ℂ D₂ˣ) (σ i₀).representation.asModule
  have h₁ : 0 < Module.finrank ℂ (τ i₀) := Module.finrank_pos
  have h₂ : 0 < Module.finrank ℂ (σ i₀) := Module.finrank_pos
  have := Nat.mul_pos h₁ (Nat.mul_pos (hm i₀) h₂)
  omega

end TwoPlace


/-- The conclusion of `DivisionTwoPlaceTraceIdentityStatement` at a specified local field `F`,
division algebra `D` of dimension `(r + 1) ^ 2` and representation `B` of `Dˣ`. -/
abbrev HasTwoPlaceTraceIdentity (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F]
    (D : Type) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    [TopologicalSpace D] [IsModuleTopology F D] (r : ℕ) (B : SmoothRep.{0, 0, 0} ℂ Dˣ) :
    Prop :=
  ∃ (F₂ : Type) (_ : Field F₂) (_ : ValuativeRel F₂) (_ : TopologicalSpace F₂)
    (_ : IsNonarchimedeanLocalField F₂) (_ : CharZero F₂)
    (D₂ : Type) (_ : DivisionRing D₂) (_ : Algebra F₂ D₂) (_ : FiniteDimensional F₂ D₂)
    (_ : Algebra.IsCentral F₂ D₂) (_ : TopologicalSpace D₂) (_ : IsModuleTopology F₂ D₂),
    Module.finrank F₂ D₂ = (r + 1) ^ 2 ∧
    letI : MeasurableSpace (GeneralLinear (r + 1) F) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) F) := ⟨rfl⟩
    letI : MeasurableSpace (GeneralLinear (r + 1) F₂) := borel _
    haveI : BorelSpace (GeneralLinear (r + 1) F₂) := ⟨rfl⟩
    letI : MeasurableSpace Dˣ := borel _
    haveI : BorelSpace Dˣ := ⟨rfl⟩
    letI : MeasurableSpace D₂ˣ := borel _
    haveI : BorelSpace D₂ˣ := ⟨rfl⟩
    haveI := JacquetLanglands.isTopologicalRing F D
    haveI := JacquetLanglands.isTopologicalRing F₂ D₂
    haveI := generalLinear_t2Space F (r + 1)
    haveI := generalLinear_locallyCompactSpace F (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F (r + 1)
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    haveI := generalLinear_t2Space F₂ (r + 1)
    haveI := generalLinear_locallyCompactSpace F₂ (r + 1)
    haveI := generalLinear_totallyDisconnectedSpace F₂ (r + 1)
    haveI := units_isTopologicalGroup F₂ D₂
    haveI := units_t2Space F₂ D₂
    haveI := units_locallyCompactSpace F₂ D₂
    haveI := units_totallyDisconnectedSpace F₂ D₂
    ∃ (J : Type) (_ : Fintype J) (_ : Subsingleton J)
      (π₁ : J → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F))
      (π₂ : J → SmoothRep.{0, 0, 0} ℂ (GeneralLinear (r + 1) F₂))
      (ψ₁ : UnitaryAdditiveCharacter F) (ψ₂ : UnitaryAdditiveCharacter F₂)
      (hπ₁ : ∀ j, Whittaker.IsGeneric ψ₁ r (π₁ j).representation)
      (hπ₂ : ∀ j, Whittaker.IsGeneric ψ₂ r (π₂ j).representation)
      (I : Type) (_ : Fintype I)
      (τ : I → SmoothRep.{0, 0, 0} ℂ Dˣ) (σ : I → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
      (hτ : ∀ i, IsAdmissible (τ i).representation)
      (hσ : ∀ i, IsAdmissible (σ i).representation)
      (m : I → ℕ) (i₀ : I)
      (μ₁ : Measure (GeneralLinear (r + 1) F)) (_ : μ₁.IsHaarMeasure)
      (μ₁' : Measure Dˣ) (_ : μ₁'.IsHaarMeasure)
      (μ₂ : Measure (GeneralLinear (r + 1) F₂)) (_ : μ₂.IsHaarMeasure)
      (μ₂' : Measure D₂ˣ) (_ : μ₂'.IsHaarMeasure),
      (∀ j, Nonempty (UnitaryCentralCharacter (π₁ j).representation)) ∧
      (∀ j, Nonempty (UnitaryCentralCharacter (π₂ j).representation)) ∧
      (∀ i, (τ i).representation.IsIrreducible) ∧
      (∀ i, (σ i).representation.IsIrreducible) ∧
      (∀ i, 0 < m i) ∧
      Nonempty ((τ i₀).representation.Equiv B.representation) ∧
      Nonempty ((σ i₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ)) ∧
      ∀ (f₁ : SchwartzBruhat (GeneralLinear (r + 1) F)) (f₁' : SchwartzBruhat Dˣ)
        (f₂ : SchwartzBruhat (GeneralLinear (r + 1) F₂)) (f₂' : SchwartzBruhat D₂ˣ),
        IsEllipticSupported (f₁ : GeneralLinear (r + 1) F → ℂ) →
        IsDivisionRegularSupported F D (f₁' : Dˣ → ℂ) →
        AreMatching μ₁ μ₁' (f₁ : GeneralLinear (r + 1) F → ℂ) (f₁' : Dˣ → ℂ) →
        IsEllipticSupported (f₂ : GeneralLinear (r + 1) F₂ → ℂ) →
        IsDivisionRegularSupported F₂ D₂ (f₂' : D₂ˣ → ℂ) →
        AreMatching μ₂ μ₂' (f₂ : GeneralLinear (r + 1) F₂ → ℂ) (f₂' : D₂ˣ → ℂ) →
        ∑ j, Character.distribution μ₁ (π₁ j).representation (hπ₁ j).2.1 f₁ *
            Character.distribution μ₂ (π₂ j).representation (hπ₂ j).2.1 f₂ =
          ∑ i, Character.distribution μ₁' (τ i).representation (hτ i) f₁' *
            ((m i : ℂ) * Character.distribution μ₂' (σ i).representation (hσ i) f₂')

/-- **The two-place character identity from the two-place trace identity, at one input.** If
the conclusion of the two-place trace identity holds for `F`, `D` and an irreducible admissible
`B`, then so does the two-place character identity. -/
theorem hasTwoPlaceCharacterIdentity_of_traceIdentityAt
    (hintegral : DivisionMatchingIntegralStatement.{0})
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F]
    {D : Type} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
    [TopologicalSpace D] [IsModuleTopology F D] {r : ℕ}
    (hn : Module.finrank F D = (r + 1) ^ 2) (B : SmoothRep.{0, 0, 0} ℂ Dˣ)
    (hT : HasTwoPlaceTraceIdentity F D r B) :
    HasTwoPlaceCharacterIdentity.{0, 0, 0} (F := F) (r + 1) B := by
  obtain ⟨F₂, _, _, _, _, _, D₂, _, _, _, _, _, _, hn₂, J, _, _, π₁, π₂, ψ₁, ψ₂, hπ₁, hπ₂, I, _,
    τ, σ, hτ, hσ, m, i₀, μ₁, _, μ₁', _, μ₂, _, μ₂', _, hω₁, hω₂, hτirr, hσirr, hm, hB', htriv,
    hid⟩ := hT
  have : ∀ i, FiniteDimensional ℂ (τ i) := fun i =>
    irreducibleDivisionUnitsFiniteDimensional.{0, 0} F D (τ i).representation (τ i).isSmooth
      (hτirr i)
  have : ∀ i, FiniteDimensional ℂ (σ i) := fun i =>
    irreducibleDivisionUnitsFiniteDimensional.{0, 0} F₂ D₂ (σ i).representation (σ i).isSmooth
      (hσirr i)
  rcases isEmpty_or_nonempty J with hJ | hJ
  · refine (not_forall_matching_trace_sum_eq_zero (F₂ := F₂) (D₂ := D₂) divisionRegularTransfer
      hintegral hn hn₂ τ σ hτ hσ hτirr hσirr m hm i₀ μ₁ μ₁' μ₂ μ₂'
      fun f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂ => ?_).elim
    rw [← hid f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂]
    exact Finset.sum_of_isEmpty _
  · obtain ⟨j⟩ := hJ
    obtain ⟨ω₁⟩ := hω₁ j
    obtain ⟨ω₂⟩ := hω₂ j
    refine hasTwoPlaceCharacterIdentity_of_matching_trace_sum (F₂ := F₂) (D₂ := D₂)
      divisionRegularTransfer divisionRegularTransfer hintegral hintegral hn hn₂ (π₁ j) (π₂ j) ψ₁ ψ₂
      (hπ₁ j) (hπ₂ j) ω₁ ω₂ τ σ hτ hσ hτirr hσirr m hm i₀ B hB' htriv μ₁ μ₁' μ₂ μ₂'
      fun f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂ => ?_
    rw [← hid f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂, Fintype.sum_subsingleton _ j]

/-- The two-place trace identity on matching tests, together with the equality of the Haar
integrals of matching regular-supported tests (`DivisionMatchingIntegralStatement`), gives the
two-place character identity in all universes. -/
theorem divisionTwoPlaceIdentity_of_traceIdentity
    (hintegral : DivisionMatchingIntegralStatement.{0})
    (hT : DivisionTwoPlaceTraceIdentityStatement) :
    DivisionTwoPlaceIdentityStatement.{u, uV, uW} := by
  refine divisionTwoPlaceIdentity_of_small twoPlaceDivisionGlobalization ?_
  refine divisionTwoPlaceIdentity_of_finiteOrder.{0, 0, 0} ?_
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn hn1 B hB hBa hω
  obtain ⟨r, rfl⟩ : ∃ r, n = r + 1 := ⟨n - 1, by omega⟩
  obtain ⟨F₂, _, _, _, _, _, D₂, _, _, _, _, _, _, hn₂, J, _, _, π₁, π₂, ψ₁, ψ₂, hπ₁, hπ₂, I, _,
    τ, σ, hτ, hσ, m, i₀, μ₁, _, μ₁', _, μ₂, _, μ₂', _, hω₁, hω₂, hτirr, hσirr, hm, hB', htriv,
    hid⟩ := hT F D r (by omega) hn B hB hBa hω
  have : ∀ i, FiniteDimensional ℂ (τ i) := fun i =>
    irreducibleDivisionUnitsFiniteDimensional.{0, 0} F D (τ i).representation (τ i).isSmooth
      (hτirr i)
  have : ∀ i, FiniteDimensional ℂ (σ i) := fun i =>
    irreducibleDivisionUnitsFiniteDimensional.{0, 0} F₂ D₂ (σ i).representation (σ i).isSmooth
      (hσirr i)
  rcases isEmpty_or_nonempty J with hJ | hJ
  · refine (not_forall_matching_trace_sum_eq_zero (F₂ := F₂) (D₂ := D₂) divisionRegularTransfer
      hintegral hn hn₂ τ σ hτ hσ hτirr hσirr m hm i₀ μ₁ μ₁' μ₂ μ₂'
      fun f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂ => ?_).elim
    rw [← hid f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂]
    exact Finset.sum_of_isEmpty _
  · obtain ⟨j⟩ := hJ
    obtain ⟨ω₁⟩ := hω₁ j
    obtain ⟨ω₂⟩ := hω₂ j
    refine hasTwoPlaceCharacterIdentity_of_matching_trace_sum (F₂ := F₂) (D₂ := D₂)
      divisionRegularTransfer divisionRegularTransfer hintegral hintegral hn hn₂ (π₁ j) (π₂ j)
      ψ₁ ψ₂ (hπ₁ j) (hπ₂ j) ω₁ ω₂ τ σ hτ hσ
      hτirr hσirr m hm i₀ B hB' htriv μ₁ μ₁' μ₂ μ₂'
      fun f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂ => ?_
    rw [← hid f₁ f₁' f₂ f₂' hf₁ hf₁' hm₁ hf₂ hf₂' hm₂, Fintype.sum_subsingleton _ j]

end Langlands.JacquetLanglands

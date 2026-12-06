import Langlands.JacquetLanglands.CentralCharacterCompatibility
import Langlands.JacquetLanglands.LocalValueComparison
import Langlands.Representation.Character.FiniteFamilyProof
import Langlands.BaseChange.EllipticDiscreteTraceSeparationStatement

/-!
# Uniqueness in the Jacquet–Langlands relation
-/

noncomputable section

namespace Langlands.JacquetLanglands

open MeasureTheory HarmonicAnalysis Langlands.CentralSimple

universe u uV uW

section DivisionSide

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- Two finite-dimensional smooth representations of `Dˣ` whose traces agree at all regular
elements have the same trace everywhere (characteristic zero). -/
theorem trace_eq_of_forall_isRegular [CharZero F] {W₁ W₂ : Type uW} [AddCommGroup W₁]
    [Module ℂ W₁] [AddCommGroup W₂] [Module ℂ W₂] [FiniteDimensional ℂ W₁]
    [FiniteDimensional ℂ W₂] (ρ₁ : Representation ℂ Dˣ W₁) (ρ₂ : Representation ℂ Dˣ W₂)
    (h₁ : IsSmooth ρ₁) (h₂ : IsSmooth ρ₂)
    (h : ∀ g' : Dˣ, IsRegular F D g' →
      LinearMap.trace ℂ W₁ (ρ₁ g') = LinearMap.trace ℂ W₂ (ρ₂ g')) (x : Dˣ) :
    LinearMap.trace ℂ W₁ (ρ₁ x) = LinearMap.trace ℂ W₂ (ρ₂ x) := by
  have := units_isTopologicalGroup F D
  have hK₁ := isOpen_setOf_eq_one ρ₁ h₁
  have hK₂ := isOpen_setOf_eq_one ρ₂ h₂
  let O : Set Dˣ := (fun y => x⁻¹ * y) ⁻¹' ({g | ρ₁ g = 1} ∩ {g | ρ₂ g = 1})
  have hO : IsOpen O := (hK₁.inter hK₂).preimage (continuous_const.mul continuous_id)
  have hxO : x ∈ O := by
    change ρ₁ (x⁻¹ * x) = 1 ∧ ρ₂ (x⁻¹ * x) = 1
    rw [inv_mul_cancel, map_one, map_one]
    exact ⟨rfl, rfl⟩
  obtain ⟨g', hg'O, hreg⟩ := exists_isRegular_mem F D hO hxO
  have hconst : ∀ {W : Type uW} [AddCommGroup W] [Module ℂ W] (ρ : Representation ℂ Dˣ W),
      ρ (x⁻¹ * g') = 1 → ρ g' = ρ x := by
    intro W _ _ ρ hρ
    have : ρ g' = ρ x * ρ (x⁻¹ * g') := by rw [← map_mul, mul_inv_cancel_left]
    rw [this, hρ, mul_one]
  rw [← hconst ρ₁ hg'O.1, ← hconst ρ₂ hg'O.2]
  exact h g' hreg

/-- Regular characters separate irreducible admissible representations of `Dˣ`, given
finite-dimensionality (characteristic zero). -/
theorem nonempty_iso_of_regular_character [CharZero F]
    (hFD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D)
    (B₁ B₂ : SmoothRep.{0, u, uW} ℂ Dˣ) (hirr₁ : B₁.representation.IsIrreducible)
    (hirr₂ : B₂.representation.IsIrreducible) (hB₁ : IsAdmissible B₁.representation)
    (hB₂ : IsAdmissible B₂.representation) :
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    (∀ g' : Dˣ, IsRegular F D g' →
      ∃ c, HasCharacterValue B₁.representation hB₁ g' c ∧
        HasCharacterValue B₂.representation hB₂ g' c) →
    Nonempty (B₁ ≅ B₂) := by
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  intro h
  have : FiniteDimensional ℂ B₁ := hFD B₁.representation B₁.isSmooth hirr₁
  have : FiniteDimensional ℂ B₂ := hFD B₂.representation B₂.isSmooth hirr₂
  have htr : ∀ x : Dˣ, LinearMap.trace ℂ B₁ (B₁.representation x) =
      LinearMap.trace ℂ B₂ (B₂.representation x) := by
    refine trace_eq_of_forall_isRegular (F := F) B₁.representation B₂.representation B₁.isSmooth
      B₂.isSmooth (fun g' hg' => ?_)
    obtain ⟨c, hc₁, hc₂⟩ := h g' hg'
    rw [(hasCharacterValue_trace _ hB₁ g').unique hc₁,
      (hasCharacterValue_trace _ hB₂ g').unique hc₂]
  let _ : MeasurableSpace Dˣ := borel Dˣ
  have _ : BorelSpace Dˣ := ⟨rfl⟩
  let μ : Measure Dˣ := Measure.haar
  have hdist : Character.distribution μ B₁.representation hB₁ =
      Character.distribution μ B₂.representation hB₂ := by
    ext f
    refine eq_of_hasLocalValue_of_support μ _ _ f fun x _ =>
      ⟨LinearMap.trace ℂ B₁ (B₁.representation x), ?_, ?_⟩
    · exact hasCharacterValue_trace _ hB₁ x μ
    · rw [htr x]
      exact hasCharacterValue_trace _ hB₂ x μ
  by_contra hne
  have hne' : ¬ Nonempty (B₁.representation.Equiv B₂.representation) :=
    fun ⟨e⟩ => hne ⟨SmoothRep.mkIso e⟩
  have hne'' : ¬ Nonempty (B₂.representation.Equiv B₁.representation) :=
    fun ⟨e⟩ => hne' ⟨e.symm⟩
  let A : Fin 2 → SmoothRep.{0, u, uW} ℂ Dˣ := ![B₁, B₂]
  have hA : ∀ i, (A i).IsAdmissible := by
    intro i
    fin_cases i
    · exact hB₁
    · exact hB₂
  have hli := Character.finiteFamilyLinearIndependence Dˣ μ 2 A hA
    (by intro i; fin_cases i; exact hirr₁; exact hirr₂)
    (by
      intro i j hij
      fin_cases i <;> fin_cases j
      · exact absurd rfl hij
      · exact hne'
      · exact hne''
      · exact absurd rfl hij)
  have h01 := hli.injective.ne (show (0 : Fin 2) ≠ 1 by decide)
  exact h01 hdist

end DivisionSide

section GeneralLinearSide

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {n : ℕ}

/-- Elliptic character values separate irreducible essentially square-integrable
representations of `GL_n(F)`, given the Library's elliptic trace separation statement. -/
theorem nonempty_iso_of_elliptic_character [CharZero F]
    (hsep : BaseChange.EllipticDiscreteTraceSeparationStatement.{u, 0, uV, uV}) (hn : 0 < n)
    (A₁ A₂ : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F))
    (hirr₁ : A₁.representation.IsIrreducible) (hirr₂ : A₂.representation.IsIrreducible)
    (hess₁ : IsEssentiallySquareIntegrable A₁.representation)
    (hess₂ : IsEssentiallySquareIntegrable A₂.representation)
    (hA₁ : IsAdmissible A₁.representation) (hA₂ : IsAdmissible A₂.representation) :
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    (∀ g : GeneralLinear n F, IsRegularElliptic g →
      ∃ c, HasCharacterValue A₁.representation hA₁ g c ∧
        HasCharacterValue A₂.representation hA₂ g c) →
    Nonempty (A₁ ≅ A₂) := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  intro h
  let _ : MeasurableSpace (GeneralLinear n F) := borel _
  have _ : BorelSpace (GeneralLinear n F) := ⟨rfl⟩
  let μ : Measure (GeneralLinear n F) := Measure.haar
  have hdist : ∀ f : SchwartzBruhat (GeneralLinear n F), BaseChange.IsEllipticSupported f →
      Character.distribution μ A₁.representation hA₁ f =
        Character.distribution μ A₂.representation hA₂ f := by
    intro f hf
    refine eq_of_hasLocalValue_of_support μ _ _ f fun x hx => ?_
    obtain ⟨c, hc₁, hc₂⟩ := h x (hf x hx)
    exact ⟨c, hc₁ μ, hc₂ μ⟩
  obtain ⟨_, ⟨e⟩⟩ := hsep F n hn μ PUnit (fun _ => A₂) A₁
    (fun _ => A₂.representation) A₁.representation (fun _ => hA₂) hA₁ (fun _ => hirr₂) hirr₁
    (fun _ => hess₂) hess₁ (fun _ => 1) (fun f hf => by
      rw [Fintype.sum_unique, one_mul]
      exact hdist f hf)
  exact ⟨SmoothRep.mkIso e⟩

end GeneralLinearSide

section Conjuncts

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D] {n : ℕ}

/-- Uniqueness on the side of `Dˣ`: two representations of `Dˣ` related to the same
representation of `GL_n(F)` are isomorphic, given finite-dimensionality of irreducible
representations of `Dˣ` (characteristic zero). -/
theorem IsJacquetLanglandsSmoothPair.nonempty_iso_right [CharZero F]
    (hFD : IrreducibleDivisionUnitsFiniteDimensional.{u, uW} F D)
    {A : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F)} {B₁ B₂ : SmoothRep.{0, u, uW} ℂ Dˣ}
    (h₁ : IsJacquetLanglandsSmoothPair F D n A B₁)
    (h₂ : IsJacquetLanglandsSmoothPair F D n A B₂) : Nonempty (B₁ ≅ B₂) := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  obtain ⟨hdim, _, _, hirr₁, hρ, hρ₁, hc₁⟩ := h₁
  obtain ⟨_, _, _, hirr₂, _, hρ₂, hc₂⟩ := h₂
  refine nonempty_iso_of_regular_character (F := F) hFD B₁ B₂ hirr₁ hirr₂ hρ₁ hρ₂ (fun g' hg' => ?_)
  have hdeg := reducedDegree_eq_of_finrank hdim
  obtain ⟨g, hg⟩ := exists_corresponds F D g' hg'
  subst hdeg
  obtain ⟨c₁, ha₁, hb₁⟩ := hc₁ g g' hg
  obtain ⟨c₂, ha₂, hb₂⟩ := hc₂ g g' hg
  have hc : c₁ = c₂ :=
    mul_left_cancel₀ (pow_ne_zero _ (neg_ne_zero.mpr one_ne_zero)) (ha₁.unique ha₂)
  exact ⟨c₁, hb₁, hc ▸ hb₂⟩

/-- Uniqueness on the side of `GL_n(F)`: two representations of `GL_n(F)` related to the same
representation of `Dˣ` are isomorphic, given that every regular elliptic element corresponds to
an element of `D` and the elliptic trace separation statement (characteristic zero). -/
theorem IsJacquetLanglandsSmoothPair.nonempty_iso_left [CharZero F]
    (hC : ∀ g : GeneralLinear n F, IsRegularElliptic g → ∃ g' : Dˣ, Corresponds F D g g')
    (hsep : BaseChange.EllipticDiscreteTraceSeparationStatement.{u, 0, uV, uV})
    {A₁ A₂ : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F)} {B : SmoothRep.{0, u, uW} ℂ Dˣ}
    (h₁ : IsJacquetLanglandsSmoothPair F D n A₁ B)
    (h₂ : IsJacquetLanglandsSmoothPair F D n A₂ B) : Nonempty (A₁ ≅ A₂) := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  obtain ⟨hdim, hirr₁, hess₁, _, hρ₁, hσ, hc₁⟩ := h₁
  obtain ⟨_, hirr₂, hess₂, _, hρ₂, _, hc₂⟩ := h₂
  have hn : 0 < n := by
    have hpos : 0 < Module.finrank F D := Module.finrank_pos
    rw [hdim] at hpos
    exact pos_of_ne_zero fun h0 => by simp [h0] at hpos
  refine nonempty_iso_of_elliptic_character hsep hn A₁ A₂ hirr₁ hirr₂ hess₁ hess₂ hρ₁ hρ₂
    (fun g hg => ?_)
  obtain ⟨g', hg'⟩ := hC g hg
  obtain ⟨c₁, ha₁, hb₁⟩ := hc₁ g g' hg'
  obtain ⟨c₂, ha₂, hb₂⟩ := hc₂ g g' hg'
  have hc : c₁ = c₂ := hb₁.unique hb₂
  exact ⟨_, ha₁, hc ▸ ha₂⟩

end Conjuncts

end Langlands.JacquetLanglands

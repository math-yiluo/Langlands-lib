import Langlands.JacquetLanglands.TransferInputs.CentralCharacterNormalization
import Langlands.JacquetLanglands.TransferInputs.DegreeOne
import Langlands.JacquetLanglands.TransferInputs.DivisionTwoPlaceIdentity
import Langlands.JacquetLanglands.TransferInputs.MatchingTwists
import Langlands.Representation.Category.Contragredient
import Mathlib.NumberTheory.Padics.LocalField

/-! # Reduction of the two-place identity to finite-order central character -/

noncomputable section

namespace Langlands.JacquetLanglands

open BinaryElementary.Reduced CentralSimple Classification

universe u uV uW

section Local

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {D : Type u} [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]

/-- The conclusion of `DivisionTwoPlaceIdentityStatement` at a specified input representation. -/
abbrev HasTwoPlaceCharacterIdentity (n : ℕ) (B : SmoothRep.{0, u, uW} ℂ Dˣ) : Prop :=
  ∃ (F₂ : Type) (_ : Field F₂) (_ : ValuativeRel F₂) (_ : TopologicalSpace F₂)
    (_ : IsNonarchimedeanLocalField F₂) (_ : CharZero F₂)
    (D₂ : Type) (_ : DivisionRing D₂) (_ : Algebra F₂ D₂) (_ : FiniteDimensional F₂ D₂)
    (_ : Algebra.IsCentral F₂ D₂) (_ : TopologicalSpace D₂) (_ : IsModuleTopology F₂ D₂),
    Module.finrank F₂ D₂ = n ^ 2 ∧
    haveI := generalLinear_t2Space F n
    haveI := generalLinear_locallyCompactSpace F n
    haveI := generalLinear_totallyDisconnectedSpace F n
    haveI := units_isTopologicalGroup F D
    haveI := units_t2Space F D
    haveI := units_locallyCompactSpace F D
    haveI := units_totallyDisconnectedSpace F D
    haveI := generalLinear_t2Space F₂ n
    haveI := generalLinear_locallyCompactSpace F₂ n
    haveI := generalLinear_totallyDisconnectedSpace F₂ n
    haveI := units_isTopologicalGroup F₂ D₂
    haveI := units_t2Space F₂ D₂
    haveI := units_locallyCompactSpace F₂ D₂
    haveI := units_totallyDisconnectedSpace F₂ D₂
    ∃ (π₁ : SmoothRep.{0, u, uV} ℂ (GeneralLinear n F))
      (π₂ : SmoothRep.{0, 0, 0} ℂ (GeneralLinear n F₂))
      (h₁ : IsSquareIntegrable π₁.representation) (h₂ : IsSquareIntegrable π₂.representation)
      (Q : Type) (_ : Fintype Q) (τ : Q → SmoothRep.{0, u, uW} ℂ Dˣ)
      (hτ : ∀ q, IsAdmissible (τ q).representation)
      (K : Q → Type) (_ : ∀ q, Fintype (K q)) (σ : (q : Q) → K q → SmoothRep.{0, 0, 0} ℂ D₂ˣ)
      (hσ : ∀ q k, IsAdmissible (σ q k).representation) (m : (q : Q) → K q → ℕ)
      (q₀ : Q) (k₀ : K q₀),
      π₁.representation.IsIrreducible ∧ π₂.representation.IsIrreducible ∧
      (∀ q, (τ q).representation.IsIrreducible) ∧
      (∀ q k, (σ q k).representation.IsIrreducible) ∧
      Pairwise (fun q q' => ¬ Nonempty ((τ q).representation.Equiv (τ q').representation)) ∧
      (∀ q, Pairwise (fun k k' =>
        ¬ Nonempty ((σ q k).representation.Equiv (σ q k').representation))) ∧
      (∀ q k, 0 < m q k) ∧
      Nonempty ((τ q₀).representation.Equiv B.representation) ∧
      Nonempty ((σ q₀ k₀).representation.Equiv (Representation.trivial ℂ D₂ˣ ℂ)) ∧
      ∀ (x : GeneralLinear n F) (x' : Dˣ) (y : GeneralLinear n F₂) (y' : D₂ˣ),
        Corresponds F D x x' → Corresponds F₂ D₂ y y' →
        ∃ (a b : ℂ) (c : Q → ℂ) (d : (q : Q) → K q → ℂ),
          HasCharacterValue π₁.representation h₁.isAdmissible x a ∧
          HasCharacterValue π₂.representation h₂.isAdmissible y b ∧
          (∀ q, HasCharacterValue (τ q).representation (hτ q) x' (c q)) ∧
          (∀ q k, HasCharacterValue (σ q k).representation (hσ q k) y' (d q k)) ∧
          a * b = ∑ q, c q * ∑ k, (m q k : ℂ) * d q k

/-- An inverse unitary twist on both first-place groups transfers a two-place identity
for the twisted division representation to one for the given representation. -/
private theorem HasTwoPlaceCharacterIdentity.untwist {n : ℕ}
    {B : SmoothRep.{0, u, uW} ℂ Dˣ} (χ : Fˣ →* ℂˣ) (hχ : IsOpen (χ.ker : Set Fˣ))
    (hunit : ∀ a, ‖(χ a : ℂ)‖ = 1)
    (h : HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) n
      (B.twist (χ.comp (coefficientNorm F D)) (hχ.preimage continuous_coefficientNorm))) :
    HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) n B := by
  obtain ⟨F₂, _, _, _, _, _, D₂, _, _, _, _, _, _, hn₂, π₁, π₂, h₁, h₂, Q, _, τ, hτ, K, _, σ,
    hσ, m, q₀, k₀, hirr₁, hirr₂, hτirr, hσirr, hτne, hσne, hm, ⟨eB⟩, eσ, hid⟩ := h
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  let χG : GeneralLinear n F →* ℂˣ := χ.comp GeneralLinear.determinant
  let χD : Dˣ →* ℂˣ := χ.comp (coefficientNorm F D)
  have hχG : IsOpen ((χG⁻¹).ker : Set (GeneralLinear n F)) :=
    isOpen_ker_inv (hχ.preimage GeneralLinear.determinantContinuous.continuous)
  have hχD : IsOpen ((χD⁻¹).ker : Set Dˣ) :=
    isOpen_ker_inv (hχ.preimage continuous_coefficientNorm)
  have hχGunit (g : GeneralLinear n F) : ‖((χG⁻¹) g : ℂ)‖ = 1 := by
    change ‖((χ (GeneralLinear.determinant g))⁻¹ : ℂˣ).val‖ = 1
    rw [Units.val_inv_eq_inv_val, norm_inv, hunit, inv_one]
  refine ⟨F₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    D₂, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    hn₂, π₁.twist χG⁻¹ hχG, π₂, h₁.unitaryTwist _ hχG hχGunit, h₂, Q, inferInstance,
    fun q => (τ q).twist χD⁻¹ hχD, fun q => (isAdmissible_twist_iff _ _ hχD).mpr (hτ q),
    K, inferInstance, σ, hσ, m, q₀, k₀, (isIrreducible_twist_iff _ _).mpr hirr₁, hirr₂,
    fun q => (isIrreducible_twist_iff _ _).mpr (hτirr q), hσirr, ?_, hσne, hm, ?_, eσ, ?_⟩
  · intro q q' hne he
    obtain ⟨e⟩ := he
    apply hτne hne
    exact ⟨by simpa only [SmoothRep.twist_representation, twist_twist_inv] using twistEquiv χD e⟩
  · refine ⟨?_⟩
    have e := twistEquiv χD⁻¹ eB
    change (Langlands.twist χD⁻¹ (τ q₀).representation).Equiv
      (Langlands.twist χD⁻¹ (Langlands.twist χD B.representation)) at e
    rw [twist_inv_twist] at e
    exact e
  · intro x x' y y' hx hy
    obtain ⟨a, b, c, d, ha, hb, hc, hd, hab⟩ := hid x x' y y' hx hy
    have hs : (χG⁻¹) x = (χD⁻¹) x' := congrArg (fun z => (χ z)⁻¹) hx.determinant_eq_coefficientNorm
    let s : ℂ := ((χD⁻¹) x' : ℂ)
    refine ⟨s * a, b, fun q => s * c q, d, ?_, hb, fun q => HasCharacterValue.twist χD⁻¹ hχD
      ((isAdmissible_twist_iff _ _ hχD).mpr (hτ q)) (hc q), hd, ?_⟩
    · simpa only [hs] using HasCharacterValue.twist χG⁻¹ hχG
        ((isAdmissible_twist_iff _ _ hχG).mpr h₁.isAdmissible) ha
    · rw [mul_assoc, hab, Finset.mul_sum]
      simp only [mul_assoc]

/-- The two-place identity in degree one uses the direct first-place transfer and the
trivial representations over `ℚ₂` at the auxiliary place. -/
private theorem hasTwoPlaceCharacterIdentity_one (hn : Module.finrank F D = 1)
    (B : SmoothRep.{0, u, uW} ℂ Dˣ) (hB : B.representation.IsIrreducible)
    (hBadm : IsAdmissible B.representation)
    (hω : ∃ ω : Fˣ →* ℂˣ,
      HasScalarCharacter B.representation (Units.map (algebraMap F D : F →* D)) ω ∧
        ∀ z, ‖(ω z : ℂ)‖ = 1) :
    HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) 1 B := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  let E := ℚ_[2]
  let π : SmoothRep.{0, 0, 0} ℂ (GeneralLinear 1 E) :=
    SmoothRep.of (Representation.trivial ℂ _ ℂ) fun _ => ⟨⊤, fun _ => rfl⟩
  let σ : SmoothRep.{0, 0, 0} ℂ Eˣ :=
    SmoothRep.of (Representation.trivial ℂ _ ℂ) fun _ => ⟨⊤, fun _ => rfl⟩
  have hπ := isSquareIntegrable_trivial_one E
  have hσ : IsAdmissible σ.representation := isAdmissible_of_finiteDimensional σ.isSmooth
  obtain ⟨A, hAsq, hA⟩ := exists_unitaryDivisionTransfer_one F D hn B hB hBadm hω
  change IsJacquetLanglandsPair F D 1 A.representation B.representation at hA
  obtain ⟨_, hAirr, _, _, _, _, hAt⟩ := hA
  obtain ⟨_, hπirr, _, hσirr, _, _, hEt⟩ := isJacquetLanglandsPair_trivial_one E
  refine ⟨E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    E, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    by simp, A, π, hAsq, hπ, Unit, inferInstance, fun _ => B, fun _ => hBadm,
    fun _ => Unit, fun _ => inferInstance, fun _ _ => σ, fun _ _ => hσ, fun _ _ => 1,
    (), (), hAirr, hπirr, fun _ => hB, fun _ _ => hσirr,
    fun _ _ hne => (hne (Subsingleton.elim _ _)).elim,
    fun _ _ _ hne => (hne (Subsingleton.elim _ _)).elim,
    fun _ _ => Nat.one_pos, ⟨Representation.Equiv.refl _⟩, ⟨Representation.Equiv.refl _⟩, ?_⟩
  intro x x' y y' hx hy
  obtain ⟨a, hax, hax'⟩ := hAt x x' hx
  obtain ⟨b, hby, hby'⟩ := hEt y y' hy
  exact ⟨a, b, fun _ => a, fun _ _ => b, by simpa using hax, by simpa using hby,
    fun _ => hax', fun _ _ => hby', by simp⟩

end Local

/-- It suffices to prove the two-place character identity in degrees greater than one
for a scalar character of finite order. -/
theorem divisionTwoPlaceIdentity_of_finiteOrder
    (hfin : ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F]
      [IsNonarchimedeanLocalField F] [CharZero F]
      (D : Type u) [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
      [TopologicalSpace D] [IsModuleTopology F D] (n : ℕ),
      Module.finrank F D = n ^ 2 → 1 < n →
      ∀ B : SmoothRep.{0, u, uW} ℂ Dˣ, B.representation.IsIrreducible →
        IsAdmissible B.representation →
        (∃ ω : Fˣ →* ℂˣ,
          HasScalarCharacter B.representation (Units.map (algebraMap F D : F →* D)) ω ∧
            ∃ m : ℕ, 0 < m ∧ ω ^ m = 1) →
        HasTwoPlaceCharacterIdentity.{u, uV, uW} (F := F) n B) :
    DivisionTwoPlaceIdentityStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn B hirr hadm hω
  have hnpos : 0 < n := by
    have hfinrank : 0 < Module.finrank F D := Module.finrank_pos
    rw [hn] at hfinrank
    exact Nat.pos_of_ne_zero (by rintro rfl; simp at hfinrank)
  rcases eq_or_lt_of_le (Nat.succ_le_of_lt hnpos) with heq | hlarge
  · subst n
    exact hasTwoPlaceCharacterIdentity_one (by simpa using hn) B hirr hadm hω
  have hdegree : reducedDegree F D = n := by
    have hspec := (reducedNorm_degree_spec F D).2
    rw [hn, ← pow_two] at hspec
    exact (Nat.pow_left_injective two_ne_zero hspec).symm
  let := hirr
  have : Nontrivial B := IsSimpleModule.nontrivial (MonoidAlgebra ℂ Dˣ) B.representation.asModule
  have := isTopologicalRing F D
  have := units_isTopologicalGroup F D
  obtain ⟨ω, hacts, hunit⟩ := hω
  have hωopen : IsOpen (ω.ker : Set Fˣ) := hacts.isOpen_ker
    ((IsModuleTopology.continuous_of_linearMap (Algebra.linearMap F D)).units_map _) B.isSmooth
  obtain ⟨χ, hχ, hχunit, _, m, hm, hfinite⟩ :=
    exists_unramified_mul_pow_finite_order ω hωopen hunit hnpos
  let χD : Dˣ →* ℂˣ := χ.comp (coefficientNorm F D)
  have hχD : IsOpen (χD.ker : Set Dˣ) := hχ.preimage continuous_coefficientNorm
  have hcentral := Langlands.JacquetLanglands.HasScalarCharacter.twist_coefficientNorm hacts χ
  rw [hdegree] at hcentral
  have htwist := hfin F D n hn hlarge (B.twist χD hχD)
    ((isIrreducible_twist_iff _ _).mpr hirr) ((isAdmissible_twist_iff _ _ hχD).mpr hadm)
    ⟨ω * χ ^ n, hcentral, m, hm, hfinite⟩
  exact htwist.untwist χ hχ hχunit

end Langlands.JacquetLanglands

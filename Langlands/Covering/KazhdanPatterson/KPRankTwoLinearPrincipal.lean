import Langlands.Covering.KazhdanPatterson.KPRankTwoLeviClasses
import Langlands.Covering.KazhdanPatterson.KPRankTwoWeylNumerator
import Langlands.BaseChange.InducedCharacterFormulaFromTwisted
import Langlands.BaseChange.TwistedInducedCharacterFormula
import Langlands.Representation.IrreducibleLine
import Langlands.LinearAlgebra.FiniteRankTensorTrace

/-! # The ordinary rank-two principal series on regular conjugacy classes -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa GeneralLinear.BlockShape BaseChange JacquetLanglands

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]

/-- The two character lines on the singleton blocks. -/
abbrev rankTwoLines (χ : Fin 2 → Fˣ →* ℂˣ) (i : Fin 2) : Representation ℂ (GeneralLinear 1 F) ℂ :=
  characterRepresentation ((χ i).comp determinant)

/-- The ordinary normalized induction of the two character lines. -/
abbrev rankTwoLinearPrincipal (χ : Fin 2 → Fˣ →* ℂˣ) :=
  (LocalFieldData.ofInstances F).normalizedProductInduced (singletons 2)
    (V := fun _ => ℂ) (rankTwoLines χ)

variable (χ : Fin 2 → Fˣ →* ℂˣ) (hχ : ∀ i, IsOpen ((χ i).ker : Set Fˣ))

include hχ

private theorem lines_admissible (i : Fin 2) : IsAdmissible (rankTwoLines χ i) := by
  apply isAdmissible_of_finiteDimensional
  intro v
  have ho : IsOpen (((χ i).comp (determinant (n := 1))).ker : Set (GeneralLinear 1 F)) :=
    (hχ i).preimage Matrix.GeneralLinearGroup.continuous_det
  refine ⟨⟨_, ho⟩, ?_⟩
  intro k
  change (χ i (determinant k.val) : ℂ) • v = v
  rw [show χ i (determinant k.val) = 1 from k.property, Units.val_one, one_smul]

/-- Admissibility of normalized induction from the two smooth character lines. -/
theorem rankTwoLinearPrincipal_admissible : IsAdmissible (rankTwoLinearPrincipal χ) :=
  isAdmissible_normalizedProductInduced (singletons 2) (V := fun _ => ℂ)
    (rankTwoLines χ) (lines_admissible χ hχ)

omit hχ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem line_trace (i : Fin 2) (a : Fˣ) :
    LinearMap.trace ℂ ℂ (rankTwoLines χ i (scalar a)) = (χ i a : ℂ) := by
  change LinearMap.trace ℂ ℂ ((χ i (determinant (scalar a : GeneralLinear 1 F)) : ℂ) •
    (1 : Module.End ℂ ℂ)) = _
  rw [Matrix.GeneralLinearGroup.det_scalar, Fintype.card_fin, pow_one, map_smul]
  simp

omit hχ [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] in
private theorem lines_irreducible (i : Fin 2) : (rankTwoLines χ i).IsIrreducible :=
  Representation.isIrreducible_of_complex_finrank_eq_one _ (Module.finrank_self ℂ)

private theorem linear_character_split (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ)
    (hd : Function.Injective d) :
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    ∃ c : ℂ, HasCharacterValue (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hχ)
      (g⁻¹ * diagonalUnits d * g) c ∧ (kpWeylDiscriminantFactor (g⁻¹ * diagonalUnits d * g) : ℂ) * c =
        rankTwoWeylNumerator (χ 0) (χ 1) d := by
  let a (j : Fin 2) := ∏ i : Fin 2, (χ i (d (rankTwoOrder j i)) : ℂ)
  have hr := isRegularSemisimple_conj ((kp_isRegularSemisimple_diagonalUnits_iff d).mpr hd) g
  refine ⟨_, inducedCharacterFormula_of_twisted twistedInducedCharacterFormula F 2 (by decide)
    (singletons 2) (fun _ => ℂ) (rankTwoLines χ) (lines_admissible χ hχ) (lines_irreducible χ)
    _ hr 2 (rankTwoLeviClasses d) (rankTwo_isLeviClassSystem g d hd) a ?_, ?_⟩
  · intro j
    dsimp only
    have : ∀ i, T2Space (GeneralLinear ((singletons 2).size i) F) := fun _ =>
      LocalFieldTopology.generalLinear_t2Space F 1
    have : ∀ i, LocallyCompactSpace (GeneralLinear ((singletons 2).size i) F) := fun _ =>
      LocalFieldTopology.generalLinear_locallyCompactSpace F 1
    have : ∀ i, TotallyDisconnectedSpace (GeneralLinear ((singletons 2).size i) F) := fun _ =>
      LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 1
    have ht := hasCharacterValue_trace ((singletons 2).blockTensor (V := fun _ => ℂ) (rankTwoLines χ))
      (FiniteTensor.isAdmissible_external _ (lines_admissible χ hχ)) (rankTwoLeviClasses d j)
    have he : LinearMap.trace ℂ (PiTensorProduct ℂ (fun _ : Fin 2 => ℂ))
        (((singletons 2).blockTensor (V := fun _ => ℂ) (rankTwoLines χ)) (rankTwoLeviClasses d j)) = a j := by
      refine (trace_map_piTensorProduct (V := fun _ : Fin 2 => ℂ)
        (fun i => rankTwoLines χ i (scalar (d (rankTwoOrder j i))))).trans ?_
      exact Finset.prod_congr rfl fun i _ => line_trace χ i _
    rwa [he] at ht
  · rw [rankTwoLeviClasses_weight g d hd a]
    simp [a, Fin.prod_univ_two, rankTwoWeylNumerator, rankTwoOrder, mul_comm]

private theorem linear_character_nonsplit (x : GeneralLinear 2 F) (hr : IsRegularSemisimple x)
    (hx : ¬∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g) :
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    HasCharacterValue (rankTwoLinearPrincipal χ) (rankTwoLinearPrincipal_admissible χ hχ) x 0 := by
  have he := inducedCharacterFormula_of_twisted twistedInducedCharacterFormula F 2 (by decide)
    (singletons 2) (fun _ => ℂ) (rankTwoLines χ) (lines_admissible χ hχ) (lines_irreducible χ)
    x hr 0 Fin.elim0 (rankTwo_isLeviClassSystem_empty x hx) Fin.elim0 (fun j => Fin.elim0 j)
  simpa only [Finset.univ_eq_empty, Finset.sum_empty] using he

/-- A single choice of ordinary character values on the regular locus, extended by
zero to all nonsplit elements. No irreducibility of the induction is needed. -/
theorem rankTwoLinearPrincipal_character :
    haveI := LocalFieldTopology.generalLinear_t2Space F 2
    haveI := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
    haveI := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
    ∃ b : GeneralLinear 2 F → ℂ,
      (∀ x, IsRegularSemisimple x → HasCharacterValue (rankTwoLinearPrincipal χ)
        (rankTwoLinearPrincipal_admissible χ hχ) x (b x)) ∧
      (∀ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), Function.Injective d →
        (kpWeylDiscriminantFactor (g⁻¹ * diagonalUnits d * g) : ℂ) * b (g⁻¹ * diagonalUnits d * g) =
          rankTwoWeylNumerator (χ 0) (χ 1) d) ∧
      ∀ x, b x ≠ 0 → ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g := by
  have := LocalFieldTopology.generalLinear_t2Space F 2
  have := LocalFieldTopology.generalLinear_locallyCompactSpace F 2
  have := LocalFieldTopology.generalLinear_totallyDisconnectedSpace F 2
  have he (x : GeneralLinear 2 F) : ∃ c : ℂ,
      (IsRegularSemisimple x → HasCharacterValue (rankTwoLinearPrincipal χ)
        (rankTwoLinearPrincipal_admissible χ hχ) x c) ∧
      (c ≠ 0 → ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g) := by
    by_cases hr : IsRegularSemisimple x
    · by_cases hx : ∃ (g : GeneralLinear 2 F) (d : Fin 2 → Fˣ), x = g⁻¹ * diagonalUnits d * g
      · obtain ⟨g, d, rfl⟩ := hx
        have hd : Function.Injective d := by
          rw [← kp_isRegularSemisimple_diagonalUnits_iff]
          unfold IsRegularSemisimple at hr ⊢
          rwa [BaseChange.charpoly_conj] at hr
        obtain ⟨c, hc, _⟩ := linear_character_split χ hχ g d hd
        exact ⟨c, fun _ => hc, fun _ => ⟨g, d, rfl⟩⟩
      · exact ⟨0, fun _ => linear_character_nonsplit χ hχ x hr hx, fun h => (h rfl).elim⟩
    · exact ⟨0, fun h => (hr h).elim, fun h => (h rfl).elim⟩
  choose b hb using he
  refine ⟨b, fun x => (hb x).1, ?_, fun x => (hb x).2⟩
  intro g d hd
  obtain ⟨c, hc, heq⟩ := linear_character_split χ hχ g d hd
  have hr := isRegularSemisimple_conj ((kp_isRegularSemisimple_diagonalUnits_iff d).mpr hd) g
  rw [((hb _).1 hr).unique hc, heq]

end Langlands.KazhdanPatterson

import Langlands.JacquetLanglands.LocalFieldNormChange
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceLocalModelTransport
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceDivisionGlobalization
import Langlands.JacquetLanglands.CorrespondenceInputs.UnitaryDivisionTransfer
import Langlands.Algebra.BrauerScalarExtension
import Langlands.Global.FiniteCompletionLocalField

/-! # Transporting inverse transfer from small local models -/

noncomputable section

open Langlands.Global Langlands.Classification
open scoped TensorProduct

namespace Langlands.JacquetLanglands

universe u v uV uW

section Pair

variable {F D : Type u} {E C : Type v}
  [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  [Field E] [ValuativeRel E] [TopologicalSpace E] [IsNonarchimedeanLocalField E]
  [DivisionRing D] [Algebra F D] [FiniteDimensional F D] [Algebra.IsCentral F D]
  [TopologicalSpace D] [IsModuleTopology F D]
  [DivisionRing C] [Algebra E C] [FiniteDimensional E C] [Algebra.IsCentral E C]
  [TopologicalSpace C] [IsModuleTopology E C]
  {n : ℕ} {V : Type uV} [AddCommGroup V] [Module ℂ V]
  {W : Type uW} [AddCommGroup W] [Module ℂ W]

set_option maxHeartbeats 2400000 in
/-- Compatible isomorphisms of the coefficient field and division algebra transport the
Jacquet–Langlands relation by pullback of both representations. -/
theorem IsJacquetLanglandsPair.comp_ringEquiv
    {π : Representation ℂ (GeneralLinear n E) V} {σ : Representation ℂ Cˣ W}
    (h : IsJacquetLanglandsPair E C n π σ) (hn : Module.finrank F D = n ^ 2)
    (e : F ≃+* E) (a : D ≃+* C) (he : Continuous e) (he' : Continuous e.symm)
    (ha : Continuous a) (ha' : Continuous a.symm)
    (hscalar : ∀ z : F, a (algebraMap F D z) = algebraMap E C (e z)) :
    IsJacquetLanglandsPair F D n
      (π.comp (BaseChange.generalLinearRingEquiv e he he').toMonoidHom)
      (σ.comp (divisionUnitsRingEquiv a ha ha').toMonoidHom) := by
  have := generalLinear_t2Space F n
  have := generalLinear_locallyCompactSpace F n
  have := generalLinear_totallyDisconnectedSpace F n
  have := units_isTopologicalGroup F D
  have := units_t2Space F D
  have := units_locallyCompactSpace F D
  have := units_totallyDisconnectedSpace F D
  have := generalLinear_t2Space E n
  have := generalLinear_locallyCompactSpace E n
  have := generalLinear_totallyDisconnectedSpace E n
  have := units_isTopologicalGroup E C
  have := units_t2Space E C
  have := units_locallyCompactSpace E C
  have := units_totallyDisconnectedSpace E C
  let eG := BaseChange.generalLinearRingEquiv (n := n) e he he'
  let eD := divisionUnitsRingEquiv a ha ha'
  refine ⟨hn, (isIrreducible_comp_continuousMulEquiv_iff _ eG).2 h.isIrreducible,
    h.isEssentiallySquareIntegrable.comp_ringEquiv e he he',
    (isIrreducible_comp_continuousMulEquiv_iff _ eD).2 h.isIrreducible_right,
    isAdmissible_comp_continuousMulEquiv _ eG h.isAdmissible,
    isAdmissible_comp_continuousMulEquiv _ eD h.isAdmissible_right, fun g d hg => ?_⟩
  have hgd : Corresponds E C (eG g) (eD d) := Corresponds.map_ringEquiv e a hscalar hg
  obtain ⟨c, hπ, hσ⟩ := h.2.2.2.2.2.2 (eG g) (eD d) hgd
  exact ⟨c, hπ.comp_equiv eG, hσ.comp_equiv eD⟩

end Pair

set_option maxHeartbeats 2600000 in
/-- Inverse transfer in `Type` gives inverse transfer with independent universe parameters.
Arithmetic globalization supplies a small local model, and essential square integrability
and the character relation transport back with the chosen local isomorphisms. -/
theorem unitaryDivisionTransferExistence_of_small
    (hArith : TwoPlaceDivisionGlobalizationStatement.{u})
    (hSmall : UnitaryDivisionTransferExistenceStatement.{0, 0, 0}) :
    UnitaryDivisionTransferExistenceStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn B hB hBa hχ
  obtain ⟨K, _, _, _, v, _, _, A, e, a, _, _, _, _, _, hv, _, _, _, he, he', ha, hscalar⟩ :=
    hArith F D n hn
  let P := FiniteCompletion K v
  let C := P ⊗[K] A
  let : CharZero P := Algebra.charZero_of_charZero K P
  let : ValuativeRel P := FiniteCompletion.valuativeRel v
  let : IsNonarchimedeanLocalField P := FiniteCompletion.isNonarchimedeanLocalField v
  let : TopologicalSpace C := moduleTopology P C
  let : IsModuleTopology P C := ⟨rfl⟩
  let : DivisionRing C := DivisionRing.ofIsUnitOrEqZero fun x =>
    (em (x = 0)).elim Or.inr fun hx => Or.inl (hv x hx)
  let : Algebra.IsCentral P C := inferInstanceAs (Algebra.IsCentral P (Langlands.Brauer.baseChange P A))
  let : FiniteDimensional P C := inferInstanceAs (FiniteDimensional P (Langlands.Brauer.baseChange P A))
  have hCp : Module.finrank P C = n ^ 2 :=
    (Algebra.finrank_eq_of_equiv_equiv e a (RingHom.ext fun x => (hscalar x).symm)).trans hn
  obtain ⟨hcont, hcont'⟩ := ha
  let eD : Cˣ ≃ₜ* Dˣ := divisionUnitsRingEquiv a hcont hcont'
  let Bp := B.pullback eD
  have hBp : Bp.representation.IsIrreducible :=
    (isIrreducible_comp_continuousMulEquiv_iff _ eD).2 hB
  have hBpa : IsAdmissible Bp.representation := isAdmissible_comp_continuousMulEquiv _ eD hBa
  obtain ⟨χ, hχB, hχu⟩ := hχ
  let χp := χ.comp (Units.map e.toMonoidHom)
  have hχp : HasScalarCharacter Bp.representation (Units.map (algebraMap P C)) χp := by
    intro z x
    have hz : eD (Units.map (algebraMap P C) z) = Units.map (algebraMap F D)
        (Units.map e.toMonoidHom z) := Units.ext (hscalar (z : P))
    change B.representation (eD (Units.map (algebraMap P C) z)) x = _
    rw [hz]
    exact hχB _ x
  obtain ⟨B₀, hB₀, hB₀a, hχ₀, ⟨eB₀⟩⟩ := exists_small_divisionRepresentation P C Bp hBp hBpa hχp
  obtain ⟨π, hπ⟩ := hSmall P C n hCp B₀ hB₀ hB₀a ⟨χp, hχ₀, fun z => hχu _⟩
  have hpair : IsJacquetLanglandsPair P C n π.representation B₀.representation := hπ
  have hscalar' (z : F) : a.symm (algebraMap F D z) = algebraMap P C (e.symm z) := by
    apply a.injective
    rw [a.apply_symm_apply, hscalar, e.apply_symm_apply]
  have hp := hpair.comp_ringEquiv hn e.symm a.symm he' he hcont' hcont hscalar'
  let πp := π.pullback (BaseChange.generalLinearRingEquiv e.symm he' he)
  let : SecondCountableTopology (GeneralLinear n F) :=
    LocalFieldTopology.generalLinear_secondCountableTopology F n
  obtain ⟨T, _, ⟨eπ⟩⟩ :=
    exists_irreducible_smoothRep_equiv_of_separable.{u, 0, uV} πp hp.isIrreducible
  have hrep : Bp.representation.comp eD.symm.toMonoidHom = B.representation := by
    ext g x
    change B.representation (eD (eD.symm g)) x = B.representation g x
    rw [eD.apply_symm_apply]
  have eB : Representation.Equiv (B₀.representation.comp (divisionUnitsRingEquiv a.symm
      hcont' hcont).toMonoidHom) B.representation := by
    change Representation.Equiv (B₀.representation.comp eD.symm.toMonoidHom) B.representation
    rw [← hrep]
    exact SmoothRep.pullbackEquiv eD.symm eB₀.symm
  exact ⟨T, hp.of_equiv eπ eB⟩

end Langlands.JacquetLanglands

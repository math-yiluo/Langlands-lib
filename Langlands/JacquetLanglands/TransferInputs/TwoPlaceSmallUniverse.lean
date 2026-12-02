import Langlands.JacquetLanglands.TransferInputs.TwoPlaceDivisionGlobalization
import Langlands.JacquetLanglands.TransferInputs.TwoPlaceLocalModelTransport
import Langlands.Algebra.BrauerScalarExtension
import Langlands.Global.FiniteCompletionLocalField

/-! # Reduction of the two-place identity to small universes -/

noncomputable section

namespace Langlands.JacquetLanglands

open Langlands.Global Langlands.Classification
open scoped TensorProduct

universe u uV uW

set_option maxHeartbeats 2100000 in
/-- The arithmetic local model reduces the two-place identity in arbitrary universes to its
instance for fields and representation carriers in `Type`. -/
theorem divisionTwoPlaceIdentity_of_small
    (hArith : TwoPlaceDivisionGlobalizationStatement.{u})
    (hSmall : DivisionTwoPlaceIdentityStatement.{0, 0, 0}) :
    DivisionTwoPlaceIdentityStatement.{u, uV, uW} := by
  intro F _ _ _ _ _ D _ _ _ _ _ _ n hn B hB hBa hχ
  obtain ⟨K, _, _, _, v, w, r, A, e, a, _, _, _, _, _, hv, _, _, _, he, he', ha, hscalar⟩ :=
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
  have hSmallB : HasTwoPlaceCharacterIdentity.{0, 0, 0} (F := P) n B₀ :=
    hSmall P C n hCp B₀ hB₀ hB₀a ⟨χp, hχ₀, fun z => hχu _⟩
  have hrep : Bp.representation.comp eD.symm.toMonoidHom = B.representation := by
    ext g x
    change B.representation (eD (eD.symm g)) x = B.representation g x
    rw [eD.apply_symm_apply]
  have eB : Representation.Equiv (B₀.representation.comp (Units.map a.symm.toMonoidHom))
      B.representation := by
    rw [← hrep]
    exact SmoothRep.pullbackEquiv eD.symm eB₀.symm
  have hscalar' (z : F) : a.symm (algebraMap F D z) = algebraMap P C (e.symm z) := by
    apply a.injective
    rw [a.apply_symm_apply, hscalar, e.apply_symm_apply]
  exact hSmallB.of_localModel e.symm a.symm he' he hcont' hcont hscalar' eB

end Langlands.JacquetLanglands

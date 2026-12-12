import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationCompactness
import Langlands.BaseChange.Unitary.SimilitudeGlobalRealizationReductionStatement

/-!
# Global realization of unramified unitary similitude data

The local fields, automorphisms and auxiliary places are constructed by the
arithmetic realization. The local profile of the algebra gives definite
signature and division at a place split in the cyclic extension. The weak
approximation and compactness lemmas apply to the actual similitude groups.
-/

noncomputable section

open NumberField
open _root_.Algebra
open Langlands.GroupScheme Langlands.Shimura
open scoped TensorProduct

namespace Langlands.BaseChange.Unitary

set_option maxHeartbeats 800000 in
/-- Assuming finite weak approximation for second-kind similitudes and totally real
cyclic étale globalization, the prescribed unramified similitude datum is realized. -/
theorem similitudeStableBaseChangeGlobalRealization
    {F Q E : Type} [Field F] [CharZero F] [TopologicalSpace F] [ValuativeRel F]
    [IsNonarchimedeanLocalField F] [Field Q] [Algebra F Q] [CommRing E] [Algebra F E] :
    SimilitudeStableBaseChangeGlobalRealizationReductionStatement
      (F := F) (Q := Q) (E := E) := by
  intro W C n l c σ hn hc hquad _hvaluation hσ hunramified
  let : IsQuadraticExtension F Q := hquad
  obtain ⟨P, ⟨eP⟩⟩ := hunramified
  obtain ⟨k, M, L, fk, nk, rk, fM, nM, rM, aM, qM, fL, nL, aL, dL, ⟨A⟩⟩ :=
    exists_similitudeGlobalRealizationFields c σ C l hc hσ P eP
  let rL := isTotallyReal_of_cyclicShiftSplit A.generator l A.realSplit
  let : IsTotallyReal L := rL
  have hcm := isField_tensor_cm_totallyReal k M L
  obtain ⟨B, rB, aB, aMB, tB, ⟨D⟩⟩ :=
    exists_definiteUnitaryDivisionProfile hn A.vD A.vP A.parity_ne.2.2.symm
      A.splitCenterAtDivision A.splitCenterAtParity
  let : FiniteDimensional M B := D.finite
  let : FiniteDimensional k B := Module.Finite.trans M B
  let : Algebra.IsCentral M B := D.central
  let : IsSimpleRing B := D.simple
  let : Nontrivial B := Module.nontrivial_of_finrank_pos (R := M) (by
    rw [D.degree]
    exact pow_pos hn _)
  let b := D.basis
  let s := D.involution.involution
  have hl : 0 < l := A.cyclic.2.1 ▸ (Module.finrank_pos : 0 < Module.finrank k L)
  have hdiv := divisionAfterExtension_of_split A.vD hcm hl A.splitAtDivision D.divisionAtPlace
  obtain ⟨hweak, hweakL⟩ := similitudeGlobalRealization_weakApproximation W hcm hdiv D.involution b
  have hG := similitude_isConnectedReductive b D.involution
  let G : SimilitudeStableBaseChangeGlobalDatum k M L B n l := {
    rank_pos := hn
    involution := D.involution
    central := D.central
    simple := D.simple
    degree := D.degree
    basis := b
    division := D.division
    cmDisjoint := hcm
    divisionAfterExtension := hdiv
    definite := D.definite
    generator := A.generator
    cyclic := A.cyclic
    realSplit := A.realSplit
    v₀ := A.v₀
    v₁ := A.v₁
    vD := A.vD
    stabilizer_ne := A.stabilizer_ne
    division_ne := A.division_ne
    cmAtStabilizer := A.cmAtStabilizer
    extensionAtStabilizer := A.extensionAtStabilizer
    quasiSplitAtPrescribed := D.quasiSplitAway A.v₀ A.division_ne.1.symm A.parity_ne.1.symm
    quasiSplitAtStabilizer := D.quasiSplitAway A.v₁ A.division_ne.2.symm A.parity_ne.2.1.symm
    splitAtDivision := A.splitAtDivision
    divisionAtPlace := D.divisionAtPlace
    divisionResidues := D.divisionResidues
    parityPlace := by
      intro h
      obtain ⟨a, ha, hparity, hres⟩ := D.parityResidue h
      exact ⟨A.vP, a, A.parity_ne.1, A.parity_ne.2.1, A.parity_ne.2.2, ha, hparity, hres,
        A.splitAtParity⟩
    splitAtInnerPlaces := by
      intro v hv
      by_cases hD : v = A.vD
      · exact hD ▸ A.splitAtDivision
      by_cases hP : v = A.vP
      · exact hP ▸ A.splitAtParity
      exact (hv (D.quasiSplitAway v hD hP)).elim
    weakApproximation := hweak
    extendedWeakApproximation := hweakL
    compactBase := compact_similitudeQuotient b s hG D.division
    compactExtension := compact_restrictedSimilitudeQuotient L b s hG hdiv }
  exact ⟨k, M, L, B, fk, fM, fL, rB, nk, nM, nL, rk, rM, rL, aM, qM, aL, dL, aB, aMB,
    tB, G, A.α, A.β, A.e, A.continuous_α, A.continuous_α_symm, A.β_scalars, A.β_conjugation,
    A.e_scalars, A.e_generator⟩

end Langlands.BaseChange.Unitary

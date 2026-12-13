import Langlands.BaseChange.Unitary.SimilitudeIwahoriTranslations
import Langlands.BaseChange.Unitary.SimilitudeIwahoriContraction
import Langlands.BaseChange.Unitary.SimilitudeGroupTopology
import Langlands.Representation.Jacquet.RankOneCompression

/-! # Iwahori invariants and torus-level invariants of Borel coinvariants -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary.SimilitudeModel

open Langlands.Jacquet

variable {S : Type*} [CommRing S] [TopologicalSpace S] [IsTopologicalRing S] [T2Space S]
  {n : ℕ} [NeZero n] (C : SimilitudeModel S n)
  {V : Type*} [AddCommGroup V] [Module ℂ V] (ρ : Representation ℂ C.G V) (hρ : IsAdmissible ρ)

include hρ in
/-- The Jacquet projection identifies Iwahori invariants with the invariants of the
intersection of the Iwahori and the torus. -/
theorem fixedJacquetMap_bijective : Function.Bijective
    (fixedJacquetMap ρ C.N C.T C.principalSeriesBorel.borel.normalizes C.iwahori) := by
  classical
  let : LinearOrder C.unitary.W := LinearOrder.lift' (Finite.equivFin C.unitary.W)
    (Finite.equivFin C.unitary.W).injective
  obtain ⟨π, hπ⟩ := C.exists_scalarUniformizer
  have hcon : IsIwahoriContraction C.iwahoriOpen C.N C.T C.oppositeRadical
      (C.contractingDiagonal π) := by
    have h := (C.borelPositiveParameter π).isIwahoriContraction
      (C.valuation_scalarUniformizer_lt_one hπ)
    change IsIwahoriContraction C.iwahoriOpen (C.standardRadical C.borelShape)
      (C.standardLevi C.borelShape) (C.standardOppositeRadical C.borelShape)
      (C.contractingDiagonal π) at h
    rwa [C.standardRadical_borelShape, C.standardLevi_borelShape,
      C.standardOppositeRadical_borelShape] at h
  let : FiniteDimensional ℂ (fixedVectors ρ C.iwahoriOpen.toSubgroup) := hρ.2 C.iwahoriOpen
  have hinj : Function.Injective
      (compressedAction ρ hρ.1 C.iwahoriOpen C.isCompact_iwahori (C.contractingDiagonal π)) :=
    compressedAction_injective_of_involutive_generators ρ hρ.1 C.iwahoriOpen C.isCompact_iwahori
      (A := C.iwahoriReflections π) (fun _ hs => hs.2.1) (fun _ hs => hs.2.2.1)
      (fun a ha _ hs => hs.2.2.2 a (C.closure_iwahoriReflections_le π ha))
      (C.contractingDiagonal_mem_reflection_closure π hπ)
  exact ⟨fixedJacquetMap_injective_of_compressedAction ρ hρ.1 C.iwahoriOpen
    C.isCompact_iwahori hcon _ hinj, fixedJacquetMap_surjective_of_iwahoriContraction ρ hρ.1
      C.isCompact_iwahori hcon _ (hρ.2 C.iwahoriOpen)⟩

/-- The Iwahori comparison, with the torus level written in Borel coordinates. -/
def iwahoriJacquetEquiv (hρ : IsAdmissible ρ) : fixedVectors ρ C.iwahori ≃ₗ[ℂ]
    fixedVectors (action ρ C.N C.T C.principalSeriesBorel.borel.normalizes)
      C.principalSeriesBorel.torusLevel.subgroup := by
  let e := LinearEquiv.ofBijective _ (C.fixedJacquetMap_bijective ρ hρ)
  exact e.trans (LinearEquiv.ofEq _ _ (congrArg (fixedVectors
    (action ρ C.N C.T C.principalSeriesBorel.borel.normalizes)) C.iwahori_comap_T))

include hρ in
/-- Nonzero Iwahori invariants give a finite, nonzero space of torus-level invariants in
Borel coinvariants. -/
theorem jacquetLevel_of_iwahori (h : fixedVectors ρ C.iwahori ≠ ⊥) :
    let E := fixedVectors (action ρ C.N C.T C.principalSeriesBorel.borel.normalizes)
      C.principalSeriesBorel.torusLevel.subgroup
    Module.Finite ℂ E ∧ Nontrivial E := by
  let e := C.iwahoriJacquetEquiv ρ hρ
  have : Module.Finite ℂ (fixedVectors ρ C.iwahori) := hρ.2 C.iwahoriOpen
  have : Nontrivial (fixedVectors ρ C.iwahori) := Submodule.nontrivial_iff_ne_bot.mpr h
  exact ⟨Module.Finite.of_surjective e.toLinearMap e.surjective, e.injective.nontrivial⟩

include hρ in
/-- In particular the torus-level Jacquet space of a spherical representation is nonzero. -/
theorem jacquetLevel_of_spherical (h : Nontrivial (fixedVectors ρ C.K.subgroup)) :
    let E := fixedVectors (action ρ C.N C.T C.principalSeriesBorel.borel.normalizes)
      C.principalSeriesBorel.torusLevel.subgroup
    Module.Finite ℂ E ∧ Nontrivial E := by
  apply C.jacquetLevel_of_iwahori ρ hρ
  apply ne_bot_of_le_ne_bot (Submodule.nontrivial_iff_ne_bot.mp h)
  intro x hx k
  exact hx ⟨k.val, C.iwahori_le_K k.property⟩

end Langlands.BaseChange.Unitary.SimilitudeModel

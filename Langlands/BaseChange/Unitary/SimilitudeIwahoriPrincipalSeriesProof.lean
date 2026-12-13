import Langlands.BaseChange.Unitary.SimilitudeIwahoriPrincipalSeriesStatement
import Langlands.BaseChange.Unitary.SimilitudeIwahoriTranslations
import Langlands.BaseChange.Unitary.SimilitudeIwahoriContraction
import Langlands.BaseChange.Unitary.SimilitudeJacquetDetection
import Langlands.Representation.Jacquet.RankOneCompression

/-! # Borel–Casselman for the similitude model -/

noncomputable section

set_option autoImplicit false

namespace Langlands.BaseChange.Unitary

open Langlands.Jacquet

universe u v w x

/-- An irreducible admissible representation with Iwahori-fixed vectors is a subquotient of
an unramified principal series. -/
theorem similitudeIwahoriPrincipalSeries : SimilitudeIwahoriPrincipalSeriesStatement.{u,v,w,x} := by
  intro S _ _ _ _ n _ C V _ _ ρ hρ hirr hfixed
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
  let hMN := C.principalSeriesBorel.decomposition.levi_le_normalizer
  have hq := fixedJacquetMap_injective_of_compressedAction ρ hρ.1 C.iwahoriOpen
    C.isCompact_iwahori hcon hMN hinj
  have hfin : FiniteDimensional ℂ (fixedVectors (action ρ C.N C.T hMN)
      (C.iwahori.comap C.T.subtype)) :=
    finiteDimensional_fixedVectors_action_of_iwahoriContraction ρ hρ.1
      C.isCompact_iwahori hcon hMN (hρ.2 C.iwahoriOpen)
  have hne : fixedVectors (action ρ C.N C.T hMN) (C.iwahori.comap C.T.subtype) ≠ ⊥ := by
    intro hbot
    obtain ⟨y, hy, hy0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hfixed
    let q := fixedJacquetMap ρ C.N C.T hMN C.iwahori
    let z := (q ⟨y, hy⟩).val
    have hz : z ∈ fixedVectors (action ρ C.N C.T hMN) (C.iwahori.comap C.T.subtype) :=
      (q ⟨y, hy⟩).property
    have hz0 : z = 0 := (Submodule.mem_bot ℂ).mp (hbot ▸ hz)
    have heq : q ⟨y, hy⟩ = q 0 := by
      rw [map_zero]
      exact Subtype.ext hz0
    exact hy0 (congrArg Subtype.val (hq heq))
  rw [C.iwahori_comap_T] at hfin hne
  exact C.isUnramifiedPrincipalSeriesSubquotient_of_jacquet ρ hρ.1 hirr hfin hne

end Langlands.BaseChange.Unitary

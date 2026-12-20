import Langlands.Endoscopy.Real.ProductCMModel
import Langlands.ClassFieldTheory.Global.LocalRelativeWeilMap
import Langlands.ClassFieldTheory.Global.LocalWeilClassMapProof
import Langlands.ClassFieldTheory.Local.WeilReciprocityExistenceProof
import Langlands.Weil.Local.ExtensionNormReciprocity
import Langlands.Weil.Local.ExtensionParameters

/-! # Induction along the local Weil map of an auxiliary CM plane -/

noncomputable section
set_option autoImplicit false
open scoped Classical Matrix NumberField

namespace Langlands.Endoscopy.Real.ProductGlobalization.CM.AuxiliaryField

open Parameter Global Global.AdelicFunctoriality Global.CompletionPadic
  ClassFieldTheory.Global.RelativeWeilGroup LocalFactor.RankOne LocalClassField Weil.Local
open scoped Global.AdelicFunctoriality.FiniteExtension

universe u
variable {K : Type u} [Field K] [NumberField K] (L : AuxiliaryField K)
  (v : FinitePlace K) (q : FinitePlacesAbove L.E v)

/-- Geometric reciprocity on the upper field packaged over the base residue prime. -/
def upperRec : ReciprocityCandidate (towerPadicField v q.1) :=
  (geometricWeilReciprocityExistenceUniqueness (residuePrime v) (towerPadicField v q.1)
    (towerPadicField v q.1).canonicalTopologicalData).choose

theorem upperRec_geometric : GeometricWeilReciprocityRelation (towerPadicField v q.1)
    (towerPadicField v q.1).canonicalTopologicalData (L.upperRec v q) :=
  (geometricWeilReciprocityExistenceUniqueness (residuePrime v) (towerPadicField v q.1)
    (towerPadicField v q.1).canonicalTopologicalData).choose_spec.1

/-- The upper character is evaluated on the inverse of geometric reciprocity. -/
def upperArtin : localWeilGroup (towerPadicField v q.1) →* (FiniteCompletion L.E q.1)ˣ where
  toFun w := (reciprocityUnits (towerPadicField v q.1) (L.upperRec v q) w)⁻¹
  map_one' := by rw [map_one, inv_one]
  map_mul' a b := by rw [map_mul, mul_inv]

theorem upperArtin_continuous : Continuous (L.upperArtin v q) := by
  change Continuous fun w => (reciprocityUnits (towerPadicField v q.1) (L.upperRec v q) w)⁻¹
  apply Continuous.inv
  have ht := congrArg (fun t : TopologicalSpace (q.1.adicCompletion L.E) =>
    letI := t
    (inferInstance : TopologicalSpace (q.1.adicCompletion L.E)ˣ))
    (ClassFieldTheory.Global.towerPadicField_topology_eq v q.1)
  let := (towerPadicField v q.1).canonicalTopologicalData.topology
  have hc := (reciprocityUnits (towerPadicField v q.1) (L.upperRec v q)).continuous
  convert hc using 1

variable {L v} {e : RecAt v}
  (he : GeometricWeilReciprocityRelation (padicField v) (padicField v).canonicalTopologicalData e)

include he in
theorem artin_completionWeilMap (w : localWeilGroup (towerPadicField v q.1)) :
    artin v e (completionWeilMap v q.1 w) =
      FiniteExtension.localUnitNorm v q.1 (L.upperArtin v q w) := by
  have hn := reciprocityUnits_extensionWeilMap (padicField v) (towerPadicField v q.1)
    (completionPadicAlgHom v q.1) e he (L.upperRec v q) (L.upperRec_geometric v q) w
  change _ = FiniteExtension.localUnitNorm v q.1
    (reciprocityUnits (towerPadicField v q.1) (L.upperRec v q) w)⁻¹
  rw [map_inv]
  exact congrArg Inv.inv hn

theorem completionWeilMap_index (h : ¬ L.Split v) :
    (completionWeilMap v q.1).toMonoidHom.range.index = 2 := by
  let := L.unique_of_not_split v h
  rw [completionWeilMap, extensionWeilMap_range_index]
  exact (localDegree_eq_global_of_unique q (fun _ => Subsingleton.elim _ _)).trans
    (Algebra.IsQuadraticExtension.finrank_eq_two K L.E)

include he in
theorem completionWeilMap_range (h : ¬ L.Split v) :
    (completionWeilMap v q.1).toMonoidHom.range = L.normWeil v e := by
  apply Subgroup.eq_of_index_dvd_index
  · rintro _ ⟨w, rfl⟩
    exact (L.mem_normWeil v e q _).mpr ⟨_, (artin_completionWeilMap q he w).symm⟩
  · rw [completionWeilMap_index q h, L.normWeil_index v e h]

variable (χ : HeckeCharacter L.E)

def upperCharacter : localWeilGroup (towerPadicField v q.1) →* ℂˣ :=
  (χ.finiteComponent q.1).toMonoidHom.comp (L.upperArtin v q)

theorem upperCharacter_continuous : Continuous (upperCharacter q χ) :=
  (χ.finiteComponent q.1).continuous.comp (L.upperArtin_continuous v q)

/-- Induction of the upper character along the map of local Weil groups. -/
def induced : LocalWeilRepresentation (padicField v) :=
  extensionInduce (padicField v) (towerPadicField v q.1) (completionPadicAlgHom v q.1)
    (FiniteRepresentation.of (characterRepresentation (upperCharacter q χ)))

namespace LocalPair

variable {χ} (P : L.LocalPair v χ)
include he in
theorem on_upper (h : ¬ L.Split v) (j : Fin 2) (w : localWeilGroup (towerPadicField v q.1)) :
    P.coord j (artin v e (completionWeilMap v q.1 w)) = upperCharacter q χ w := by
  rw [artin_completionWeilMap q he, P.on_norm h]
  rfl

include he in
theorem extension_induction (h : ¬ L.Split v) :
    ∃ T : (Fin 2 → ℂ) ≃ₗ[ℂ] induced q χ,
      ∀ (w : WeilAt v) (d : SL₂) (x : Fin 2 → ℂ),
        T (((diagonalRep e P.coord).val (w, d)).val *ᵥ x) =
          (induced q χ).representation w (T x) := by
  let ι := (completionWeilMap v q.1).toMonoidHom
  have hi : Function.Injective ι := extensionWeilMap_injective (padicField v)
    (towerPadicField v q.1) (completionPadicAlgHom v q.1)
  let θ := (upperCharacter q χ).comp (InductionAlong.rangeInverse ι hi)
  let : ι.range.FiniteIndex := ⟨by rw [show ι.range.index = 2 from completionWeilMap_index q h]; decide⟩
  have hr (j : Fin 2) (s : ι.range) : P.coord j (artin v e s) = θ s := by
    have hm := P.on_upper q he h j (InductionAlong.rangeInverse ι hi s)
    change P.coord j (artin v e (ι (InductionAlong.rangeInverse ι hi s))) = θ s at hm
    rwa [InductionAlong.apply_rangeInverse] at hm
  exact diagonalRep_induction e P.coord ι.range θ (P.injective h) (completionWeilMap_index q h) hr

end LocalPair
end Langlands.Endoscopy.Real.ProductGlobalization.CM.AuxiliaryField

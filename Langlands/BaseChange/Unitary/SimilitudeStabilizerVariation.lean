import Langlands.BaseChange.Unitary.SimilitudeTranslationCriterion
import Langlands.BaseChange.Unitary.SimilitudeSupportedExtension
import Langlands.BaseChange.Unitary.SimilitudeSupportedSymbol
import Langlands.BaseChange.Unitary.SimilitudeUnramifiedEmbedding
import Langlands.BaseChange.Unitary.SimilitudeNormCohomologyProof

/-! # Stabilizer variation from a nonsplit centralizer factor -/

noncomputable section

open AlgebraicGeometry CategoryTheory NumberField
open Langlands.CentralSimple
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.SU3Root (conjugation conjugation_unique)
open Langlands.Shimura Langlands.Shimura.AlgebraInvolution.SchemeModel Langlands.TraceFormula
open Langlands.TraceFormula.AdelicGroupAutomorphism
open scoped CategoryTheory.MonObj TensorProduct Classical

namespace Langlands.BaseChange.Unitary

open SimilitudeTorus

set_option autoImplicit false
set_option quotPrecheck false
set_option maxHeartbeats 4200000
set_option maxRecDepth 4000
set_option backward.isDefEq.respectTransparency true
set_option backward.isDefEq.respectTransparency.types true

variable {k M L B K P : Type} [Field k] [NumberField k] [IsTotallyReal k]
  [Field M] [NumberField M] [IsTotallyComplex M] [Algebra k M] [Algebra.IsQuadraticExtension k M]
  [Field L] [NumberField L] [Algebra k L] [FiniteDimensional k L]
  [Ring B] [Algebra k B] [Algebra M B] [IsScalarTower k M B]
  [Field K] [NumberField K] [Field P] [NumberField P]
  [Algebra k K] [Algebra K P] [Algebra M P] [Algebra k P]
  [IsScalarTower k K P] [IsScalarTower k M P] [Algebra.IsQuadraticExtension K P]
  [FiniteDimensional k K] [FiniteDimensional K P]
  {n l : ℕ} (D : SimilitudeStableBaseChangeGlobalDatum k M L B n l)
local notation "s" => D.involution.involution
local notation "G" => globalSimilitudeGroup D.basis s
variable {g : RationalGroupPoints k (globalSimilitudeGroup D.basis D.involution.involution)}
  (C : SimilitudeRegularCentralizerFields D K P g)

variable [hpush : Algebra.IsPushout k M K P]
include hpush

theorem hasStabilizerTranslation_of_no_embedding (a : SimilitudeNormCohomologyMaps k K P M n l)
    (h : ¬Nonempty (M →ₐ[k] K ⊗[k] (FiniteCompletion k D.v₁))) :
    HasStabilizerTranslation D C a := by
  apply hasStabilizerTranslation_of_supported D C a
  intro _ hl b
  obtain ⟨u, hu, hb⟩ := exists_supported_of_no_embedding h b.val
  refine ⟨u, hu, hb, supported_extension_eq_one hu ?_⟩
  let : FiniteDimensional k M :=
    .of_finrank_pos (by rw [Algebra.IsQuadraticExtension.finrank_eq_two]; decide)
  let : IsGalois k L := D.cyclic.isGalois
  let : IsCyclic (L ≃ₐ[k] L) := isCyclic_of_orderOf_eq_card D.generator (by
    rw [IsGalois.card_aut_eq_finrank, D.cyclic.2.1, D.cyclic.2.2.2.1])
  obtain ⟨e⟩ := D.cmAtStabilizer.nonempty_tensor_embedding D.extensionAtStabilizer hl
  exact resolution_surjective_of_embedding e

include C in
theorem normFibreCohomology_of_no_embedding
    (h : ¬Nonempty (M →ₐ[k] K ⊗[k] (FiniteCompletion k D.v₁))) :
    ∃ m : ℕ, SimilitudeNormFibreCohomology D g m := by
  obtain ⟨a⟩ := similitudeNormCohomologyMaps (M := M) (P := P) n l C.rank
  have ht := hasStabilizerTranslation_of_no_embedding D C a h
  exact ⟨_, K, P, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, C, a, rfl, fibreObstruction_of_translation D C a ht⟩

end Langlands.BaseChange.Unitary

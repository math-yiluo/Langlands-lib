import Langlands.Endoscopy.GenericIntertwining.ArthurMeasureConjugation
import Langlands.Endoscopy.GenericIntertwining.SplitBCRootConjugation
import Langlands.Endoscopy.GenericIntertwining.SplitBCArthurMeasureStatement
import Langlands.Analysis.Local.QuotientKernelSupport

/-! # Arthur's measures for `Sp_{2n}` and `SO_{2n+1}` under conjugation by Tits lifts

Proof of `SplitBCArthurMeasureTransportStatement`: conjugation by a Tits lift of a signed
permutation carries `splitBCArthurMeasure F b n μF Q Q'` to the measure of the conjugate pair.
-/

noncomputable section

open MeasureTheory
open scoped ENNReal Matrix Langlands.PadicField.CanonicalLocalField
open scoped Langlands.Endoscopy.SplitBC.PadicPoints

namespace Langlands.Endoscopy.GenericIntertwining

universe u v w

open ArthurMeasure

/-- **Measurability of Arthur's parametrization.** Let `G` be a locally compact second
countable group of invertible matrices over a second countable Hausdorff topological field `L`,
and `N'` a closed subgroup of `G`. For matrices `Y_q`, the map
`t ↦ cosetOf (expMat (∑_q t_q Y_q))` into `(N ∩ N') \ N'` is measurable for the Borel
σ-algebras. -/
theorem measurable_cosetOf_expMat {L : Type v} [Field L] [TopologicalSpace L]
    [IsTopologicalRing L] [T2Space L] [SecondCountableTopology L] [MeasurableSpace L]
    [BorelSpace L] {D : ℕ} {G : Subgroup (GeneralLinear D L)} [LocallyCompactSpace G]
    [SecondCountableTopology G] {N N' : Subgroup G} (hN' : IsClosed (N' : Set G))
    {S : Type w} [Fintype S] (Y : S → Matrix (Fin D) (Fin D) L) :
    @Measurable _ _ _ (borel _) (fun t : S → L =>
      cosetOf (N := N) (N' := N') (expMat (∑ q, t q • Y q))) := by
  classical
  let : MeasurableSpace (WeylQuotient N N' 1) := borel _
  have : BorelSpace (WeylQuotient N N' 1) := ⟨rfl⟩
  let : MeasurableSpace (Matrix (Fin D) (Fin D) L) := borel _
  have : BorelSpace (Matrix (Fin D) (Fin D) L) := ⟨rfl⟩
  let : MeasurableSpace N' := borel _
  have : BorelSpace N' := ⟨rfl⟩
  have : LocallyCompactSpace N' := hN'.isClosedEmbedding_subtypeVal.locallyCompactSpace
  have : SecondCountableTopology N' := TopologicalSpace.Subtype.secondCountableTopology (N' : Set G)
  have : PolishSpace N' := QuotientIntegration.polishSpace_of_locallyCompact_group N'
  have hι : MeasurableEmbedding
      (fun y : N' => (((y : G) : GeneralLinear D L) : Matrix (Fin D) (Fin D) L)) :=
    Continuous.measurableEmbedding
      (Units.continuous_val.comp (continuous_subtype_val.comp continuous_subtype_val))
      (fun y z hyz => Subtype.ext (Subtype.ext (Units.ext hyz)))
  have hA : Measurable (fun t : S → L => expMat (∑ q, t q • Y q)) := by
    apply Continuous.measurable
    unfold expMat
    fun_prop
  have hg : Measurable (fun y : N' => (Quotient.mk _ y : WeylQuotient N N' 1)) :=
    continuous_quotient_mk'.measurable
  unfold cosetOf
  exact measurable_dite_choose hι hA hg _

/-- Proof of `SplitBCArthurMeasureTransportStatement`. -/
theorem splitBCArthurMeasureTransport : SplitBCArthurMeasureTransportStatement.{u} := by
  intro p _ F b n ψ μF c d a x hread Q _ Q' _ R R' h h' Φ Φ' hΦ
  have := LocalFieldTopology.secondCountableTopology F.Carrier
  have := LocalFieldTopology.generalLinear_secondCountableTopology F.Carrier (SplitBC.size b n)
  have : SecondCountableTopology (SplitBC.points b n F.Carrier) :=
    TopologicalSpace.Subtype.secondCountableTopology
      (SplitBC.points b n F.Carrier : Set (GeneralLinear (SplitBC.size b n) F.Carrier))
  obtain ⟨σ, ε, hε1, hX⟩ : ∃ (σ : SplitBCArthurMeasure.roots b n ≃ SplitBCArthurMeasure.roots b n)
      (ε : SplitBCArthurMeasure.roots b n → F.Carrier), (∀ q, ε q = 1 ∨ ε q = -1) ∧
      ∀ q, ((x.rep : GeneralLinear (SplitBC.size b n) F.Carrier) :
          Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) F.Carrier) *
        SplitBCArthurMeasure.rootVector b n F.Carrier q.1 *
        (((x.rep : GeneralLinear (SplitBC.size b n) F.Carrier)⁻¹ :
          GeneralLinear (SplitBC.size b n) F.Carrier) :
            Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) F.Carrier) =
        ε q • SplitBCArthurMeasure.rootVector b n F.Carrier (σ q).1 := by
    have hWW' := Units.mul_inv (x.rep : GeneralLinear (SplitBC.size b n) F.Carrier)
    have hJ : ((x.rep : GeneralLinear (SplitBC.size b n) F.Carrier) :
          Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) F.Carrier)ᵀ *
        SplitBC.gram b n F.Carrier *
        ((x.rep : GeneralLinear (SplitBC.size b n) F.Carrier) :
          Matrix (Fin (SplitBC.size b n)) (Fin (SplitBC.size b n)) F.Carrier) =
        SplitBC.gram b n F.Carrier := by
      have h1 := (Subgroup.mem_inf.mp (x.rep : SplitBC.points b n F.Carrier).2).1
      rw [UnitaryGroup.mem_ofForm_iff] at h1
      simpa only [AlgHom.coe_id, Matrix.map_id] using h1
    cases b
    · have hW : ((x.rep : GeneralLinear (SplitBC.size .sp n) F.Carrier) :
          Matrix (Fin (SplitBC.size .sp n)) (Fin (SplitBC.size .sp n)) F.Carrier) =
          ClassicalTits.matrix .symplectic F.Carrier a := hread
      exact SplitBCArthurMeasure.exists_conj_rootVector
        (ρ := ClassicalTits.row .symplectic a) (c := ClassicalTits.coeff .symplectic F.Carrier a)
        (fun k l => by rw [hW]; rfl) hWW' hJ
        (fun j => SplitBCArthurMeasure.tits_coeff_sp a j)
    · have hW : ((x.rep : GeneralLinear (SplitBC.size .oddSO n) F.Carrier) :
          Matrix (Fin (SplitBC.size .oddSO n)) (Fin (SplitBC.size .oddSO n)) F.Carrier) =
          ClassicalTits.matrix .odd F.Carrier a := hread
      exact SplitBCArthurMeasure.exists_conj_rootVector
        (ρ := ClassicalTits.row .odd a) (c := ClassicalTits.coeff .odd F.Carrier a)
        (fun k l => by rw [hW]; rfl) hWW' hJ
        (fun j => SplitBCArthurMeasure.tits_coeff_oddSO a j)
  have hε0 : ∀ q, ε q ≠ 0 := fun q => by
    rcases hε1 q with hq | hq <;> rw [hq]
    · exact one_ne_zero
    · exact neg_ne_zero.mpr one_ne_zero
  have hε : ∀ q, MeasurePreserving (fun t => ε q * t) μF.val.measure μF.val.measure := by
    intro q
    rcases hε1 q with hq | hq
    · simp only [hq, one_mul]
      exact MeasurePreserving.id _
    · simp only [hq, neg_one_mul]
      exact Measure.measurePreserving_neg _
  refine arthurMeasure_lintegral_conj μF.val.measure
    (fun q : SplitBCArthurMeasure.roots b n => SplitBCArthurMeasure.rootVector b n F.Carrier q.1)
    1 x σ ε hε0 hε (fun _ => rfl) hX h h' Φ Φ' ?_ hΦ
  let _ : MeasurableSpace (WeylQuotient Q.N Q'.N 1) := borel _
  exact (measurable_cosetOf_expMat (N := Q.N) Q'.closed _).aemeasurable

end Langlands.Endoscopy.GenericIntertwining

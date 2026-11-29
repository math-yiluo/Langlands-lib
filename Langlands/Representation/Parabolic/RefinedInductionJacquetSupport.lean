import Langlands.Representation.Aubert.QuasicuspidalCutSupport
import Langlands.Representation.CuspidalSupport.IrreducibleLeviAdmissibilityProof
import Langlands.Representation.CuspidalSupport.LeviAdmissibleFactorizationProof
import Langlands.Representation.Parabolic.RefinedInductionJacquetTensor
import Langlands.Representation.Tensor.SmoothSubquotients

/-! # Constituent support of normalized induction after Jacquet on a Levi -/

noncomputable section

namespace Langlands.Parabolic

open GeneralLinear Geometric CuspidalSupport

universe uF uV

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)
  {n : ℕ} (B : BlockShape n) (Q S : BlockRefinement B)

/-- Every irreducible constituent obtained by applying refined induction after
Jacquet to an irreducible constituent of a quasicuspidal block induction
already occurs in the original block induction. -/
def RefinedInductionJacquetSupportStatement : Prop :=
  0 < n →
    letI := T.topology
    ∀ (A : RefinedInductionTensor.Factors.{uF,max uF uV} F T B Q),
      (∀ i, (A i).HasFiniteLength) →
      (∀ i, IsLeviQuasicuspidal (Q i) (A i).representation) →
      ∀ π : SmoothRep.{0,uF,max uF uV} ℂ (B.Levi F.Carrier), π.IsIrreducible →
        SmoothRep.IsSubquotient π (FiniteTensor.externalSmoothObject
          (fun i => (T.normalizedParabolicInductionFunctor (Q i)).obj (A i))) →
        SmoothRep.HasConstituentSupportIn
          ((T.normalizedRefinedInductionFunctor B S).obj
            ((T.normalizedRefinedJacquetFunctor B S).obj π))
          (FiniteTensor.externalSmoothObject
            (fun i => (T.normalizedParabolicInductionFunctor (Q i)).obj (A i)))

set_option maxHeartbeats 1000000 in
theorem refinedInductionJacquet_constituentSupport :
    RefinedInductionJacquetSupportStatement.{uF,uV} T B Q S := by
  intro hn
  let := T.topology
  intro A hAf hAq π hπ hπsub D hD hDsub
  have hAdm := irreducibleLeviAdmissibility.{uF,max uF uV} F T n B
  obtain ⟨πs, hπs, _, ⟨eπ⟩⟩ :=
    padicLeviAdmissibleFactorization.{uF,max uF uV} p F T n hn B π hπ (hAdm π hπ)
  obtain ⟨Ds, hDs, _, ⟨eD⟩⟩ :=
    padicLeviAdmissibleFactorization.{uF,max uF uV} p F T n hn B D hD (hAdm D hD)
  let := T.leviTopologicalGroup B
  let I := fun i => (T.normalizedParabolicInductionFunctor (Q i)).obj (A i)
  let J := fun i => (T.normalizedParabolicInductionFunctor (S i)).obj
    ((T.normalizedJacquetFunctor (S i)).obj (πs i))
  have hπtensor : SmoothRep.IsSubquotient (FiniteTensor.externalSmoothObject πs)
      (FiniteTensor.externalSmoothObject I) :=
    hπsub.of_iso_left (SmoothRep.mkIso eπ)
  have hDtensor : SmoothRep.IsSubquotient (FiniteTensor.externalSmoothObject Ds)
      (FiniteTensor.externalSmoothObject J) :=
    (hDsub.of_iso_left (SmoothRep.mkIso eD)).of_iso_right (SmoothRep.mkIso
      (RefinedInductionJacquetTensor.equiv T B S π.representation πs eπ))
  have hSub (i : Fin B.length) : SmoothRep.IsSubquotient (Ds i) (I i) := by
    have hπi := FiniteTensor.isSubquotient_smooth_factor_of_external hπs hπtensor i
    have hDi := FiniteTensor.isSubquotient_smooth_factor_of_external hDs hDtensor i
    exact Aubert.QuasicuspidalCutSupport.inductionJacquet_constituentSupport.{uF,uV}
      F T (Q i) (S i) (B.positive i) (A i) (hAf i) (hAq i)
      (πs i) hπi (Ds i) (hDs i) hDi
  exact (FiniteTensor.isSubquotient_external hSub).of_iso_left (SmoothRep.mkIso eD).symm

end Langlands.Parabolic

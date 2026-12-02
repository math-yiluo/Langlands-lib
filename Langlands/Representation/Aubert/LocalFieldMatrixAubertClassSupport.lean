import Langlands.Representation.Aubert.General.LocalFieldMatrixQuasicuspidalCutClassProof
import Langlands.Representation.Aubert.ActualFixedFactorVector

/-! Support of matrix Aubert classes on a single quasicuspidal induction. -/

noncomputable section

set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 2500000

namespace Langlands.Aubert.LocalFieldGraded

open _root_.CategoryTheory GeneralLinear Geometric SmoothRep VirtualRepresentation
open SmoothRep.IrreducibleGrothendieckProof SmoothRep.IrreducibleOperator
open SmoothRep.FiniteLengthGrothendieckGroup
open AllFieldBZ (LocalFieldPackage)
open AllFieldBZ.LocalFieldPackage.TopologicalData
open CuspidalSupport (IsLeviQuasicuspidal)
open General.RationalPointFamily.GL

universe u v

theorem factorMap_support_subset {G : Type u} [Group G] [TopologicalSpace G]
    (A B : SmoothRep.{0,u,max (u + 1) v} ℂ G) (hA : A.HasFiniteLength) (hB : B.HasFiniteLength)
    (h : HasConstituentSupportIn A B) :
    (factorMap (ofRepresentation A hA)).support ⊆ (compositionFactors ⟨B,hB⟩).support := by
  rw [factorMap_ofRepresentation]
  intro c hc
  obtain ⟨Q, hQ, rfl⟩ := SmoothRep.IrreducibleIsoClass.exists_eq c
  exact (mem_support_compositionFactors_iff_isSubquotient ⟨B,hB⟩ Q hQ).mpr
    (h Q hQ ((mem_support_compositionFactors_iff_isSubquotient ⟨A,hA⟩ Q hQ).mp hc))

theorem factorMap_matrixAubert_support {F : Type u} [Field F] (T : LocalFieldData F)
    {n : ℕ} (hn : 0 < n)
    (h : LocalFieldMatrixParabolicExactLength.{u,v} T n) (B : BlockShape n) :
    letI := T.topology
    ∀ (σ : SmoothRep.{0,u,max (u + 1) v} ℂ (B.Levi F)) (hσ : σ.HasFiniteLength),
      IsLeviQuasicuspidal B σ.representation →
      let P := (T.normalizedParabolicInductionFunctor B).obj σ
      let hP := (h B).1 σ hσ
      ∀ (π : SmoothRep.{0,u,max (u + 1) v} ℂ (GeneralLinear n F)) (hπ : π.HasFiniteLength),
        IsSubquotient π P →
        (factorMap (localFieldMatrixAlternatingOperator T n h (ofRepresentation π hπ))).support ⊆
          (compositionFactors ⟨P,hP⟩).support := by
  let := T.topology
  classical
  let _ : Fintype (BlockShape n) := Fintype.ofFinite _
  intro σ hσ hqc P hP π hπ hsub c hc
  by_contra hcp
  apply (Finsupp.mem_support_iff.mp hc)
  have hs (C : BlockShape n) := localFieldMatrixQuasicuspidalCutConstituentSupport.{u,v} T
    hn B C σ hσ hqc π hsub
  have hzero (C : BlockShape n) :
      factorMap (ofRepresentation ((T.normalizedParabolicInductionFunctor C).obj
        ((T.normalizedJacquetFunctor C).obj π)) ((h C).1 _ ((h C).2.2.1 π hπ))) c = 0 :=
    Finsupp.notMem_support_iff.mp (fun hc' =>
      hcp (factorMap_support_subset _ P _ hP (hs C) hc'))
  simp only [localFieldMatrixAlternatingOperator, LinearMap.sum_apply, LinearMap.smul_apply,
    LinearMap.comp_apply, map_ofRepresentation, map_sum, map_smul, Finsupp.finsetSum_apply,
    Finsupp.smul_apply]
  apply Finset.sum_eq_zero
  exact fun C _ => by rw [hzero C, smul_zero]

end Langlands.Aubert.LocalFieldGraded

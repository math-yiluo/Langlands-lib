import Langlands.Covering.KazhdanPatterson.KPCoverEisensteinInstance
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentFromResidueInputs
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalTypeProof

/-!
# Finite exceptional factorization from smooth intertwining continuation

A common meromorphic domain for the longest intertwining integral suffices for the
finite factorization, together with the comparison of residue kernels.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open NumberField GlobalClassFieldTheory.Reciprocity Langlands.Global
open Langlands.Covering.GenuineAutomorphic

attribute [local instance] trivialCoefficientAction

universe u

/-- The kernel comparison and the meromorphic continuation of the longest integral extracted
from the smooth-section statement imply finite exceptional factorization. -/
def KPThetaFiniteFactorizationFromSmoothSections : Prop :=
  KPExceptionalGlobalKernelStatement.{u} → KPCoverSmoothSectionsStatement.{u} →
    KPThetaFiniteFactorizationStatement.{u}

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem kpThetaFiniteFactorizationFromSmoothSections : KPThetaFiniteFactorizationFromSmoothSections.{u} := by
  intro hKernel hSmooth K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  let _ : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let μ := adeleCovolumeHaar K
  have hμ : IsCovolumeOneAdeleHaar μ := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs
    hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hK := hKernel K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ
  have hM := (hSmooth K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε μ hε hμ).2.1
  have hC : KPLongIntertwiningContinuationProperties D c hOpen hπ hA σ hσ ε μ := by
    apply kpLongIntertwiningContinuationProperties_of_meromorphicContinuation D c hOpen hπ hA σ hσ
      ε μ hμ
    intro ω l hω hl
    let ω₁ := kpEisensteinWeylCharacter D c σ hσ Fin.revPerm ω
    have hω₁ := (isConjugateCharacter_iff_kpEisensteinWeylCharacter D c σ hσ Fin.revPerm ω ω₁).mpr rfl
    obtain ⟨M, U, h⟩ := hM ω l hω hl Fin.revPerm ω₁ hω₁
    exact ⟨M, U, fun f hf => ⟨(h f hf).1, (h f hf).2.2⟩⟩
  have hLong := kpExceptionalLongResidueLocalFactorizationStatement_holds K n hζ r c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε μ hμ
  have hLongNonvanishing := kpExceptionalLongIntertwinerNonvanishing K n hζ r c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε μ hε hμ
  have hfac := kpExceptionalResidueLocalFactorizationProperties_of_longContinuation hζ c hc ρ hJ s hs
    hOpen hπ σ hσ ε hε μ hK hC hLong
  have hnv : KPExceptionalResidueNonvanishingProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε :=
    exists_ne_zero_of_isKPExceptionalResidue_of_longContinuation D c hOpen hπ hA σ hσ ε μ hK hC
      hLongNonvanishing
  have hcomp := kpThetaFiniteComponentProperties_of_residueInputs hζ c hc ρ hJ s hs hOpen hπ
    σ hσ ε hε hfac hnv
  exact kpThetaFiniteFactorizationProperties_of_local hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ hcomp
    (kpThetaFiniteLocalTypeStatement K n hζ r c hc ρ J hJ s hs hcoeff ε hε)

end Langlands.KazhdanPatterson

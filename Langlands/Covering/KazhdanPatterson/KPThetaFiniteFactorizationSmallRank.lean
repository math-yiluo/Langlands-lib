import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentFromResidueInputs
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteLocalTypeProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalGlobalKernelSmallRank
import Langlands.Covering.KazhdanPatterson.KPEisensteinSmallRank

/-!
# Finite exceptional factorization in ranks zero and one

The finite part of Kazhdan and Patterson, *Metaplectic forms*, Theorem II.2.1,
for covers with at most one diagonal coordinate.
-/

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u

/-- The finite restricted tensor factorization of the exceptional representation for `GL₀`
and `GL₁`. The rank restriction is `Subsingleton (Fin r)`. -/
def KPThetaFiniteFactorizationSmallRank : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε),
    Subsingleton (Fin r) →
    KPThetaFiniteFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε hε

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
theorem kpThetaFiniteFactorizationSmallRank : KPThetaFiniteFactorizationSmallRank.{u} := by
  intro K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε hr
  let _ : CompactSpace (AdeleQuotient K) := compactSpace_adeleQuotient K
  let μ := adeleCovolumeHaar K
  have hμ : IsCovolumeOneAdeleHaar μ := isCovolumeOneAdeleHaar_adeleCovolumeHaar K
  let D := WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs
  let σ := WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor
  have hσ := WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs
    hcoeff hTor
  have hA (a : rootsOfUnity n K) : a ^ n = 1 :=
    Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property)
  have hK := kpExceptionalGlobalKernelSmallRank D c hOpen hπ hA σ hσ ε μ hr
  have hC := kpEisensteinSmallRankContinuation D c hOpen hπ hA σ hσ ε μ hr
  have hLong := kpExceptionalLongResidueLocalFactorizationStatement_holds K n hζ r c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε hε μ hμ
  have hLongNonvanishing := kpExceptionalLongIntertwinerNonvanishing K n hζ r c hc ρ J hJ s hs
    hcoeff hTor hOpen hπ ε μ hε hμ
  have hfac := kpExceptionalResidueLocalFactorizationProperties_of_inputs hζ c hc ρ hJ s hs
    hOpen hπ σ hσ ε hε μ hK hC hLong
  have hnv : KPExceptionalResidueNonvanishingProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε :=
    exists_ne_zero_of_isKPExceptionalResidue D c hOpen hπ hA σ hσ ε μ hK hC hLongNonvanishing
  have hcomp := kpThetaFiniteComponentProperties_of_residueInputs hζ c hc ρ hJ s hs hOpen hπ
    σ hσ ε hε hfac hnv
  exact kpThetaFiniteFactorizationProperties_of_local hζ c hc ρ hJ s hs ε hε hOpen hπ σ hσ hcomp
    (kpThetaFiniteLocalTypeStatement K n hζ r c hc ρ J hJ s hs hcoeff ε hε)

end Langlands.KazhdanPatterson

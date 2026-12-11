import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingReduction
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResidueLocalFactorizationProof
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongIntertwinerNonvanishingProof
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentReduction

/-!
# Isotypy of the exceptional residue at one finite place

The residue limit gives equivariance at each finite place. Local factorization
through the intertwining integral and nonvanishing then give single-place isotypy.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter NumberField IsDedekindDomain KTheory GlobalClassFieldTheory.Reciprocity
open Langlands.GeneralLinear Langlands.Automorphic
open Langlands.Global Langlands.Covering.GenuineAutomorphic
open NormalizedTwoCocycle.Extension (projection)
open scoped Classical

attribute [local instance] trivialCoefficientAction finitePlaceLocalArtinCompletionValuativeRel
  finitePlaceLocalArtinCompletionIsNonarchimedeanLocalField

universe u

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  (hζ : (primitiveRoots n K).Nonempty) {r : ℕ} (c : ℤ)
  (hc : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker ≤
      Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
  (ρ : ∀ v : KTheory.NumberFieldPlace K,
    (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
  {J : ∀ v : KTheory.NumberFieldPlace K,
    Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v))}
  (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
    J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
  (s : ∀ v : KTheory.NumberFieldPlace K, J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
  (hs : ∀ v (x : J v), (s v x).right = x.val)

set_option hygiene false in
local notation "D₀" => WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs

variable [∀ v, TopologicalSpace ((D₀).localCocycle v).Extension]
  [∀ v, IsTopologicalGroup ((D₀).localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen ((D₀).liftedLevel v : Set ((D₀).localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection ((D₀).localCocycle v)))
  (σ : RationalGL K r →* (D₀).cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D₀ (σ γ) = AdelicGL.rational K r γ)
  (ε : rootsOfUnity n K →* ℂˣ) (hε : Function.Injective ε)

set_option maxRecDepth 4096 in
set_option maxHeartbeats 600000 in
/-- Local factorization and nonvanishing on the given cover imply isotypy at each finite place. -/
theorem kpThetaFiniteComponentProperties_of_residueInputs
    (hfac : KPExceptionalResidueLocalFactorizationProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hnv : KPExceptionalResidueNonvanishingProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε) :
    KPThetaFiniteComponentProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ v Dv hDv P hP g hg U' μ hμ I hI
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm
    (hmero 0 (Submodule.zero_mem _) 1).2.1
  have hlin := hθ.map_add_smul D₀ c hOpen hπ _ σ hσ ω hω hl hchamber hmero hΛm
  have hfac' := hfac ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ v Dv hDv P hP g hg μ hμ
  have hnv' := hnv ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ
  let _ := Dv.topology
  refine isRightTranslationIsotypic_of_factorization _ _ I I.toLinearMap.rangeRestrict
    (LinearMap.surjective_rangeRestrict _) ?_ ?_ _ θ hlin.1 hlin.2 ?_ ?_ ?_
  · exact fun g x => Subtype.ext (LinearMap.congr_fun (I.isIntertwining' g) x)
  · exact fun x hx => congrArg Subtype.val hx
  · intro f hf x
    refine kpExceptionalResidue_rightTranslation_of_infinite_eq_one D₀ c hOpen hπ _ σ hσ ω
      hω hl hchamber hmero hfilter hθ hf ?_
    rw [kpFinitePlaceAdelicEmbedding_apply]
    exact infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v _
  · with_reducible exact hfac' I hI
  · with_reducible exact hnv'

end Properties

/-- Local factorization and nonvanishing of the exceptional Eisenstein residue imply its
isotypy at any finite place. -/
def KPThetaFiniteComponentFromResidueInputs : Prop :=
  KPExceptionalResidueLocalFactorizationStatement.{u} → KPExceptionalResidueNonvanishingStatement.{u} →
    KPThetaFiniteComponentStatement.{u}

theorem kpThetaFiniteComponentFromResidueInputs : KPThetaFiniteComponentFromResidueInputs.{u} := by
  intro hfac hnv K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaFiniteComponentProperties_of_residueInputs hζ c hc ρ hJ s hs hOpen hπ _ _ ε hε
    (hfac K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hnv K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

/-- The comparison with the normalized long intertwiner and meromorphic continuation imply
single-place isotypy of the exceptional residue. -/
def KPThetaFiniteComponentFromGlobalKernelAndContinuation : Prop :=
  KPExceptionalGlobalKernelStatement.{u} → KPEisensteinContinuationStatement.{u} →
    KPThetaFiniteComponentStatement.{u}

theorem kpThetaFiniteComponentFromGlobalKernelAndContinuation :
    KPThetaFiniteComponentFromGlobalKernelAndContinuation.{u} := by
  intro hK hC
  exact kpThetaFiniteComponentFromResidueInputs
    (kpExceptionalResidueLocalFactorizationStatement_of_inputs hK hC
      kpExceptionalLongResidueLocalFactorizationStatement_holds)
    (kpExceptionalResidueNonvanishingReduction hK hC kpExceptionalLongIntertwinerNonvanishing)

end Langlands.KazhdanPatterson

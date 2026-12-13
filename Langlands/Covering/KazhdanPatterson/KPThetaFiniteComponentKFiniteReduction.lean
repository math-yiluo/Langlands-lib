import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueLocalFactorizationKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueNonvanishingKFiniteStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueKFiniteEquivariance
import Langlands.Covering.KazhdanPatterson.KPExceptionalLongResiduePlacePlumbing
import Langlands.Covering.KazhdanPatterson.KPThetaFiniteComponentReduction

/-! # Isotypy of compact-finite residues at one finite place -/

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
theorem kpThetaFiniteComponentKFiniteProperties_of_residueInputs
    (hfac : KPExceptionalResidueLocalFactorizationKFiniteProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε)
    (hnv : KPExceptionalResidueNonvanishingKFiniteProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε) :
    KPThetaFiniteComponentKFiniteProperties hζ c hc ρ hJ s hs hOpen hπ σ hσ ε hε := by
  intro ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ v Dv hDv P hP g hg U' μ hμ I hI
  have hΛm : ∀ i j : Fin r, i < j → MeromorphicOn (Λ i j) Set.univ := fun i j hij => (hΛ i j hij).1
  have hfilter := neBot_nhdsWithin_kpExceptionalResidueDomain n hΛm
    (hmero 0 (Submodule.zero_mem _) 1).2.1
  have hlin := hθ.map_add_smul_kFinite D₀ c hOpen hπ _ σ hσ ω hω hl hchamber hmero hΛm
  have hfac' := hfac ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ v Dv hDv P hP g hg μ hμ
  have hnv' := hnv ω l hω hl hexc χ hχ Λ hΛ Eis U hchamber hmero θ hθ
  let _ := Dv.topology
  refine isRightTranslationIsotypic_of_factorization _ _ I I.toLinearMap.rangeRestrict
    (LinearMap.surjective_rangeRestrict _) ?_ ?_ _ θ hlin.1 hlin.2 ?_ ?_ ?_
  · exact fun g x => Subtype.ext (LinearMap.congr_fun (I.isIntertwining' g) x)
  · exact fun x hx => congrArg Subtype.val hx
  · intro f hf x
    refine kpExceptionalResidue_kFinite_rightTranslation_of_infinite_eq_one D₀ c hOpen hπ _ σ hσ ω
      hω hl hchamber hmero hfilter hθ hf ?_
    rw [kpFinitePlaceAdelicEmbedding_apply]
    exact infinite_kpNumberFieldAdelicProjection_localEmbedding D₀ v _
  · with_reducible exact hfac' I hI
  · with_reducible exact hnv'

end Properties

/-- Local factorization and nonvanishing of the compact-finite residue imply its
isotypy at any finite place. -/
def KPThetaFiniteComponentKFiniteReduction : Prop :=
  KPExceptionalResidueLocalFactorizationKFiniteStatement.{u} → KPExceptionalResidueNonvanishingKFiniteStatement.{u} →
    KPThetaFiniteComponentKFiniteStatement.{u}

theorem kpThetaFiniteComponentKFiniteReduction : KPThetaFiniteComponentKFiniteReduction.{u} := by
  intro hfac hnv K _ _ n _ hζ r c hc ρ J hJ s hs hcoeff hTor _ _ hOpen hπ ε hε
  exact kpThetaFiniteComponentKFiniteProperties_of_residueInputs hζ c hc ρ hJ s hs hOpen hπ _ _ ε hε
    (hfac K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)
    (hnv K n hζ r c hc ρ J hJ s hs hcoeff hTor hOpen hπ ε hε)

end Langlands.KazhdanPatterson

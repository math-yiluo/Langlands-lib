import Langlands.Analysis.Meromorphic.RootFactorizedExpansion
import Langlands.Covering.KazhdanPatterson.KPCoverBorelSectionTransport

/-! # Finite meromorphic expansions of the Borel intertwining operator -/

noncomputable section

universe u w

open AlgebraicGeometry CategoryTheory Filter MeasureTheory NumberField Topology
open Langlands.Analysis.Meromorphic Langlands.Covering.CentralCover
open Langlands.Covering.GenuineAutomorphic Langlands.GeneralLinear Langlands.Global
open Langlands.GroupScheme Langlands.GroupScheme.GeneralLinear
open Langlands.Automorphic.GroupSchemeFunctions (AdelicDifferentialCommutator)
open Langlands.NormalizedTwoCocycle.Extension (projection)

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Analysis.Meromorphic

variable {X Y : Type*} [AddCommGroup X] [Module ℂ X]
  {Reg : ℝ → X → Prop} {Op : X → Y → ℂ}

/-- If the values of an operator with a finite meromorphic expansion belong to a second
subspace, one can take the spanning functions in the intersection of the subspaces. -/
theorem HasMeromorphicExpansion.restrict_submodule (V W : Submodule ℂ (Y → ℂ))
    (h : HasMeromorphicExpansion Reg (· ∈ V) Op) (hW : ∀ μ, Op μ ∈ W) :
    HasMeromorphicExpansion Reg (· ∈ V ⊓ W) Op := by
  classical
  obtain ⟨k, ψ, coeff, D, hψ, hcoeff, R, hR⟩ := h
  let T : (Fin k → ℂ) →ₗ[ℂ] (Y → ℂ) := Fintype.linearCombination ℂ ψ
  let S := W.comap T
  obtain ⟨P, hP⟩ := S.subtype.exists_leftInverse_of_injective S.ker_subtype
  let Q : (Fin k → ℂ) →ₗ[ℂ] (Y → ℂ) := T.comp (S.subtype.comp P)
  let ψ' (i : Fin k) := Q (Pi.single i (1 : ℂ))
  refine ⟨k, ψ', coeff, D, fun i => ?_, hcoeff, R, fun μ hμ g => ?_⟩
  · have hV (c : Fin k → ℂ) : T c ∈ V := by
      rw [show T c = ∑ i, c i • ψ i from Fintype.linearCombination_apply _ _ _]
      exact V.sum_mem fun i _ => V.smul_mem (c i) (hψ i)
    exact ⟨hV _, (P (Pi.single i 1)).property⟩
  · let c : Fin k → ℂ := fun i => coeff i μ
    have hc : T c = Op μ := by
      funext y
      rw [show T c = ∑ i, c i • ψ i from Fintype.linearCombination_apply _ _ _,
        Finset.sum_apply, hR μ hμ y]
      rfl
    have hcS : c ∈ S := by
      change T c ∈ W
      rw [hc]
      exact hW μ
    have hPc : P c = (⟨c, hcS⟩ : S) := DFunLike.congr_fun hP (⟨c, hcS⟩ : S)
    have hQc : Q c = Op μ := by
      change T (P c : S) = Op μ
      rw [hPc]
      exact hc
    have hsum : ∑ i, c i • Pi.single i (1 : ℂ) = c := by
      simp only [← Pi.single_smul, smul_eq_mul, mul_one]
      exact LinearMap.sum_single_apply (fun _ : Fin k => ℂ) c
    calc
      Op μ g = Q c g := congrFun hQc.symm g
      _ = Q (∑ i, c i • Pi.single i (1 : ℂ)) g := congrArg (fun x => Q x g) hsum.symm
      _ = ∑ i, coeff i μ * ψ' i g := by
        simp only [map_sum, map_smul, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, c, ψ']

end Langlands.Analysis.Meromorphic

namespace Langlands.KazhdanPatterson

attribute [local instance] trivialCoefficientAction

variable {K : Type u} [Field K] [NumberField K] {r n : ℕ} [NeZero n] {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A)
  (c : ℤ) (σ : RationalGL K r →* D.cocycle.Extension) (s : Equiv.Perm (Fin r))
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hpowers : ∀ a : A, a ^ n = 1)

local notation "E" => D.cocycle.Extension
local notation "p" => kpNumberFieldAdelicProjection D
local notation "Kinf" => kpArchimedeanCompact K r

private local instance : MeasurableSpace (Adeles K) := borel _

/-- In the coordinate parameters, the normalized standard Borel operator has a finite
meromorphic expansion in compact-finite inducing sections of the target character. -/
def HasKPBorelIntertwiningSectionExpansion (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    (ω' : kpPowerCenterPreimage D c →* ℂˣ) (f : E → ℂ) : Prop :=
  HasMeromorphicExpansion IsKPRegularParameter
    (· ∈ kpArchimedeanFiniteEisensteinSections D σ c hOpen hπ hpowers hσ ω')
    (kpStandardBorelIntertwiningOperator D σ hpowers s f)

set_option maxHeartbeats 1300000 in
/-- A finite meromorphic expansion of the normalized operator in automorphic functions
on the standard Borel cover quotient yields one in KP sections for the conjugate character. -/
theorem hasKPBorelIntertwiningSectionExpansion_of_automorphic
    (hσ : ∀ x, p (σ x) = AdelicGL.rational K r x)
    {N d : ℕ} (rho : MatrixRepresentation (kpLinearScheme K r) (Fin N))
    (hsmooth : SmoothOfRelativeDimension d (kpLinearScheme K r).X.hom)
    (hcalc : AdelicDifferentialCommutator K (kpLinearScheme K r) hsmooth)
    {ω ω' : kpPowerCenterPreimage D c →* ℂˣ} {f : E → ℂ}
    (hf : f ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω)
    (hω : IsConjugateCharacter (σ (permGL K s)) ω ω')
    (haar : Measure (Adeles K)) (hhaar : IsCovolumeOneAdeleHaar haar)
    (h : letI := D.adelicTopology
      HasMeromorphicExpansion IsKPRegularParameter
        (IsCoverAutomorphicFunctionOn hsmooth hcalc (kpCoverProjection D)
          (kpStandardBorelCoverSubgroup D σ hpowers) Kinf rho)
        (kpStandardBorelIntertwiningOperator D σ hpowers s f)) :
    HasKPBorelIntertwiningSectionExpansion D c σ s hOpen hπ hpowers hσ ω' f := by
  let := D.adelicTopology
  let V := kpBorelSmoothRationalInvariantFunctions D σ
  let B := (FiniteVectors.subrepresentation
    ((Whittaker.rightTranslation ℂ E).comp (infiniteCompactPreimage p).subtype)).toSubmodule
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hpowers hσ
  let W := borelInducedLawSubmodule p U (kpPowerCenterPreimage D c)
    (kpPowerCenterPreimage_le_borelPreimage D c) ω'
  let Op := kpStandardBorelIntertwiningOperator D σ hpowers s f
  have hVW : HasMeromorphicExpansion IsKPRegularParameter (· ∈ V ⊓ B) Op := by
    obtain ⟨k, ψ, coeff, Dom, hψ, hc, hR⟩ := h
    refine ⟨k, ψ, coeff, Dom, fun i => ?_, hc, hR⟩
    refine ⟨mem_kpBorelSmoothRationalInvariantFunctions D σ hpowers (hψ i).1 (hψ i).2.1, ?_⟩
    change IsInfiniteCompactFinite p (ψ i)
    have hK := (hψ i).2.2.1
    rw [kpArchimedeanCompact, isInfiniteSubgroupFinite_generalLinear_iff,
      generalLinearMatrixProjection_kpCoverProjection] at hK
    exact hK
  have hw (ν : Fin r → ℂ) : Op ν ∈ W :=
    kpStandardBorelIntertwiningOperator_mem_inducedLawSubmodule D c σ s
      hOpen hπ hpowers hσ hf hω haar hhaar ν
  obtain ⟨k, ψ, coeff, Dom, hψ, hc, hR⟩ := hVW.restrict_submodule (V ⊓ B) W hw
  refine ⟨k, ψ, coeff, Dom, fun i => ?_, hc, hR⟩
  change ψ i ∈ kpEisensteinSections D c σ hOpen hπ hpowers hσ ω' ⊓ B
  rw [kpEisensteinSections_eq_inf]
  exact ⟨⟨(hψ i).1.1, (hψ i).2⟩, (hψ i).1.2⟩

end Langlands.KazhdanPatterson

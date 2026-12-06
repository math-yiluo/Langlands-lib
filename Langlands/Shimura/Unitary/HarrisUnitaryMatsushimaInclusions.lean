import Langlands.Shimura.Unitary.HarrisUnitaryMatsushimaSpectrumProof
import Langlands.Shimura.Unitary.HarrisUnitaryConstituentClosure

/-! # The inclusions in the compact quotient cohomology decomposition -/

noncomputable section

open MeasureTheory
open scoped Classical DirectSum TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 1600000

namespace Langlands.Shimura

open Langlands.Archimedean Langlands.Archimedean.HarishChandraPair
open Langlands.QuotientIntegration

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 2000] quotientBorel

variable {n : ℕ} {I : Type} [Fintype I] [DecidableEq I] {d : I}
  {Δ : Subgroup (HarrisUnitaryGroup n I d)}

local notation "P" => harrisUnitaryStabilizerPair n I d
local notation "Kc" => harrisUnitaryCompact n I d
local notation "S∞" => harrisUnitarySmoothQuotient n I d Δ
local notation "R" => harrisUnitarySmoothCompactAction n I d Δ
local notation "Q" => LeftQuotient Δ

private local instance : AddCommGroup S∞ := Submodule.addCommGroup _

/-- The compact-finite coefficient module of a spectral summand includes in the smooth
functions as an intertwiner. -/
def HarrisUnitaryMatsushimaSummand.inclusion
    {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    {L : HarrisUnitaryQuotientL2 n I d Δ}
    (S : HarrisUnitaryMatsushimaSummand n I d Δ L π) :
    coefficientIntertwiners S.compactAction S.lieAction R π :=
  ⟨S.space.subtype, mem_coefficientIntertwiners.mpr ⟨S.compactAction_apply, S.lieAction_apply⟩⟩

/-- Every compact-finite vector in a spectral summand is killed by a monic polynomial in the
elliptic sum of the squares of the real right derivatives. -/
theorem HarrisUnitaryMatsushimaSummand.exists_monic_squareSum [CompactSpace Q]
    {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    {L : HarrisUnitaryQuotientL2 n I d Δ}
    (S : HarrisUnitaryMatsushimaSummand n I d Δ L π) (hn : 0 < n)
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) (f : S.space) :
    ∃ p : Polynomial ℂ, p.Monic ∧ Polynomial.aeval
      (harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamilyFin n I d)) p f.val = 0 := by
  have hspace : S.space = harrisUnitaryConstituent L S.hilbert := S.space_eq
  have hf : f.val ∈ harrisUnitaryConstituent L S.hilbert := by
    rw [← hspace]
    exact f.property
  obtain ⟨V, hV, hfin, hK, hfV⟩ := exists_finite_compact_stable L (le_refl _)
    (harrisUnitaryConstituent_compact L S.hilbert_invariant) hf
  let := hfin
  let A := harrisUnitarySquareSumOperator Δ (harrisUnitarySquareFamilyFin n I d)
  have hAV : ∀ v ∈ V, A v ∈ V :=
    squareSum_mem_of_compact_stable hn hπ L S.hilbert_closed S.hilbert_invariant
      S.hilbert_nonzero S.hilbert_irreducible hV hK
  exact ⟨(A.restrict hAV).charpoly, LinearMap.charpoly_monic _,
    Langlands.Automorphic.CuspidalAdmissible.aeval_charpoly_restrict_apply A hAV hfV⟩

private theorem cohomologyMap_eq_comp_of_eq
    {K 𝔤 V W X : Type*} [Group K] [LieRing 𝔤] [LieAlgebra ℂ 𝔤]
    [AddCommGroup V] [Module ℂ V] [AddCommGroup W] [Module ℂ W]
    [AddCommGroup X] [Module ℂ X] (pair : HarishChandraPair K 𝔤)
    {ρV : Representation ℂ K V} {πV : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ V}
    {ρW : Representation ℂ K W} {πW : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ W}
    {ρX : Representation ℂ K X} {πX : 𝔤 →ₗ⁅ℂ⁆ Module.End ℂ X}
    (a : coefficientIntertwiners ρV πV ρW πW)
    (b : coefficientIntertwiners ρW πW ρX πX)
    (f : coefficientIntertwiners ρV πV ρX πX)
    (hf : coefficientIntertwinersComp a b = f) (q : ℕ) :
    pair.cohomologyMap f q = (pair.cohomologyMap b q).comp (pair.cohomologyMap a q) := by
  rw [← hf, cohomologyMap_comp]

private theorem directSum_surjective_of_equivs {J : Type*} [DecidableEq J]
    {V W : J → Type*} {X : Type*}
    [∀ j, AddCommGroup (V j)] [∀ j, Module ℂ (V j)]
    [∀ j, AddCommGroup (W j)] [∀ j, Module ℂ (W j)]
    [AddCommGroup X] [Module ℂ X]
    (c : ∀ j, V j ≃ₗ[ℂ] W j) (e : X ≃ₗ[ℂ] (⨁ j, W j))
    (a : ∀ j, V j →ₗ[ℂ] X) (b : ∀ j, W j →ₗ[ℂ] X)
    (he : e.symm.toLinearMap = DirectSum.toModule ℂ J X b)
    (hfactor : ∀ j, a j = (b j).comp (c j).toLinearMap) :
    Function.Surjective (DirectSum.toModule ℂ J X a) := by
  let e' := (DFinsupp.mapRange.linearEquiv c).trans e.symm
  have h : e'.toLinearMap = DirectSum.toModule ℂ J X a := by
    change e.symm.toLinearMap.comp (DirectSum.lmap fun j => (c j).toLinearMap) = _
    rw [he]
    apply DirectSum.linearMap_ext
    intro j
    apply LinearMap.ext
    intro x
    simp only [LinearMap.comp_apply, DirectSum.lmap_lof, DirectSum.toModule_lof, hfactor]
  rw [← h]
  exact e'.surjective

set_option cleanup.letToHave false in
set_option Elab.async false in
private theorem harrisUnitaryMatsushimaInclusions_of_decomposition
    [DiscreteTopology Δ] [CompactSpace Q]
    (L : HarrisUnitaryQuotientL2 n I d Δ)
    (hn : 1 < n) {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π)
    {J : Type} (H : J → Submodule ℂ (Lp ℂ 2 L.measure))
    (hH : ∀ j, H j ≠ ⊥ ∧ IsClosed (H j : Set (Lp ℂ 2 L.measure)) ∧
      (∀ g f, f ∈ H j → L.rightAction g f ∈ H j) ∧
      ∀ T : Submodule ℂ (Lp ℂ 2 L.measure), T ≤ H j →
        IsClosed (T : Set (Lp ℂ 2 L.measure)) →
        (∀ g f, f ∈ T → L.rightAction g f ∈ T) → T = ⊥ ∨ T = H j)
    (hsum : IsHilbertSum ℂ (fun j => ↥(H j)) (fun j => (H j).subtypeₗᵢ)) :
    ∃ S : J → HarrisUnitaryMatsushimaSummand n I d Δ L π,
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (ρ : Representation ℂ (HarrisUnitaryGroup n I d) W)
        (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisUnitaryDifferential ρ ξ) (q : ℕ),
        Function.Surjective (DirectSum.toModule ℂ J
          ((P).tensorCohomology R π (ρ.comp (Kc).subtype) ξ q)
          (fun j => (P).cohomologyMap
            (tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion) q)) := by
  classical
  have hc (j : J) := (hH j).2.1
  have hi (j : J) := (hH j).2.2.1
  let S (j : J) := harrisUnitarySpectralSummand L hn hπ (harrisUnitaryHarishChandra n I d)
    (H j) (hc j) (hi j) (hH j).1 (hH j).2.2.2
  refine ⟨S, ?_⟩
  intro W _ _ _ ρ ξ hξ q
  have hdec (j : J) : L.HasSmoothDecomposition (H j) :=
    harrisUnitarySmoothProjection_preservesSmooth n I d hn Δ inferInstance inferInstance
      L (H j) (hc j) (hi j)
  let e := harrisUnitarySmoothCohomologyEquivDirectSum L hn hπ H hc hi hsum hdec
    (harrisUnitarySmoothCohomologyFinite n I d)
    (harrisUnitarySmoothSeparation_of_completeness (harrisUnitarySmoothCompleteness n I d)) ρ ξ hξ q
  let c (j : J) := harrisUnitaryConstituentCohomologyEquiv L (Nat.zero_lt_of_lt hn)
    hπ (hc j) (hi j) (ρ.comp (Kc).subtype) ξ q
  let a (j : J) := tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ
    (harrisUnitaryConstituentInclusion L (Nat.zero_lt_of_lt hn) hπ (hc j) (hi j))
  let b (j : J) := tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ
    (harrisUnitarySmoothPartInclusion L (Nat.zero_lt_of_lt hn) hπ (hc j) (hi j))
  have hmaps (j : J) : coefficientIntertwinersComp (a j) (b j) =
      tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion := by
    apply Subtype.ext
    apply TensorProduct.ext'
    intro v w
    change
      ((b j).1 ((a j).1 (v ⊗ₜ[ℂ] w))) =
        (tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion).1 (v ⊗ₜ[ℂ] w)
    simp only [a, b, tensorCoefficientIntertwiners_coe, LinearMap.rTensor_tmul]; rfl
  let includeConstituent (j : J) := (P).cohomologyMap
    (tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion) q
  let includeSmooth (j : J) := (P).cohomologyMap (b j) q
  have he : e.symm.toLinearMap = DirectSum.toModule ℂ J _ includeSmooth := by
    rfl
  have hfactor (j : J) :
      includeConstituent j = (includeSmooth j).comp (c j).toLinearMap := by
    have hcomp := cohomologyMap_eq_comp_of_eq
      (V := ((S j).space : Type) ⊗[ℂ] W)
      (W := (harrisUnitarySmoothPart L (H j) : Type) ⊗[ℂ] W)
      (X := (S∞ : Type) ⊗[ℂ] W) (P) (a j) (b j)
      (tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion) (hmaps j) q
    exact hcomp
  have hsurj := directSum_surjective_of_equivs
    (V := fun j => (P).tensorCohomology (S j).compactAction (S j).lieAction
      (ρ.comp (Kc).subtype) ξ q)
    (W := fun j => (P).tensorCohomology
      (harrisUnitaryRestrictCompact _ (harrisUnitarySmoothPart_compact L (hi j)))
      (BGChase.restrictLie π _
        (harrisUnitarySmoothPart_lie L (Nat.zero_lt_of_lt hn) hπ (hc j) (hi j)))
      (ρ.comp (Kc).subtype) ξ q)
    (X := (P).tensorCohomology R π (ρ.comp (Kc).subtype) ξ q)
    c e includeConstituent includeSmooth he hfactor
  exact hsurj

/-- The maps on relative cohomology induced by the inclusions of the compact-finite spectral
summands jointly give a surjection from their algebraic direct sum. -/
theorem exists_harrisUnitaryMatsushimaInclusions [DiscreteTopology Δ] [CompactSpace Q]
    (hn : 1 < n) {π : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ S∞}
    (hπ : IsHarrisUnitarySmoothQuotientDifferential n I d Δ π) :
    ∃ (L : HarrisUnitaryQuotientL2 n I d Δ) (J : Type)
      (S : J → HarrisUnitaryMatsushimaSummand n I d Δ L π),
      ∀ (W : Type) [AddCommGroup W] [Module ℂ W] [Module.Finite ℂ W]
        (ρ : Representation ℂ (HarrisUnitaryGroup n I d) W)
        (ξ : HarrisUnitaryLieAlgebra n I →ₗ⁅ℂ⁆ Module.End ℂ W)
        (_ : IsHarrisUnitaryDifferential ρ ξ) (q : ℕ),
        Function.Surjective (DirectSum.toModule ℂ J
          ((P).tensorCohomology R π (ρ.comp (Kc).subtype) ξ q)
          (fun j => (P).cohomologyMap
            (tensorCoefficientIntertwiners (ρ.comp (Kc).subtype) ξ (S j).inclusion) q)) := by
  obtain ⟨J, hJ, hsum⟩ :=
    harrisUnitaryQuotientL2_discreteDecomposition n I d Δ inferInstance inferInstance
  exact ⟨harrisUnitaryQuotientL2 n I d Δ inferInstance inferInstance, J,
    harrisUnitaryMatsushimaInclusions_of_decomposition _ hn hπ (fun j : J => j.val)
      (fun j => hJ j.val j.property) hsum⟩

end Langlands.Shimura

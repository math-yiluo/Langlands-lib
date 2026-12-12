import Langlands.Covering.CentralCoverComponentEquations

/-! # Residual equations of covering Eisenstein-system solutions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Filter Set
open scoped BigOperators CategoryTheory.MonObj Classical ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option linter.unusedSectionVars false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm StandardParabolicFamily WeightedSiegel

namespace CoverLocalFinitenessData

variable {E Δ : Type*} {r n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  (X : CoverLocalFinitenessData E Δ r n W)

/-- Polynomial degree in a root or central direction of the component. -/
def dirDegree (J : Δ → Prop) : ({β : Δ // ¬ J β} ⊕ Fin r) → ℕ :=
  Sum.elim (fun β => X.degree β.1) X.centralDegree

/-- Lower coefficients for the coordinate shift. A negative central
direction uses the normalized reversal of the central polynomial. -/
def dirCoeff (J : Δ → Prop) (s : W) (ε : Fin r → Bool) :
    (k : {β : Δ // ¬ J β} ⊕ Fin r) → Fin (X.dirDegree J k) → ℂ
  | .inl β => fun q => (X.D β.1 s).coeff q
  | .inr l => fun q => if ε l then (X.centralD l s).coeff q else
      (X.centralD l s).coeff (X.centralDegree l - q) / (X.centralD l s).coeff 0

end CoverLocalFinitenessData

namespace CoverStandardRadicalLifts

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Δ" => simpleRelativeRoots 𝓕.i 𝓕.ν
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" J "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val J)
local notation "V[" J "]" => adelicPoints F G U[J]
local notation "X[" J "]" => AdelicSubgroupPoints.RationalQuotient F G U[J]
local notation "p₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "closed[" J "]" => isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν (Subtype.val J)
local notation "ν[" J "]" => normalizedRationalQuotientHaarMeasure F G U[J] (hclosed := closed[J])

variable {Ua : simpleRelativeRoots 𝓕.i 𝓕.ν → GroupScheme (Spec (CommRingCat.of F))}
  [∀ α, IsAffine (Ua α).X.left] {u : ∀ α, Ua α ⟶ G} [∀ α, IsClosedImmersion (u α).hom.hom.left]
  {t : simpleRelativeRoots 𝓕.i 𝓕.ν → AdelicGroupPoints F 𝓕.T.toGrp} {r : ℕ}
  {z : Fin r → AdelicGroupPoints F 𝓕.T.toGrp}
  (D : LocalFinitenessCoverData π σ 𝓕.i 𝓕.ν u t z)

include hπ in
/-- The prescribed root and central shifts have the lifted Levi commutation
and radical normalization properties needed for the orthant estimates. -/
theorem isLiftedLeviNormalizingPoint_of_groupData :
    (∀ (β : Δ) (J : Idx), β.val ∉ J.1 → IsLiftedLeviNormalizingPoint (π := π) J (D.a β)) ∧
      ∀ (l : Fin r) (J : Idx), IsLiftedLeviNormalizingPoint (π := π) J (D.central l) := by
  refine ⟨fun β J hβ => ?_, fun l J => ?_⟩
  · refine isLiftedLeviNormalizingPoint_of_positiveTorus hπ J (t β) (D.groupData.2.1 β)
      ?_ (D.a β) (D.project_torusLift ⟨t β, D.groupData.2.1 β⟩)
    intro root hroot
    exact D.groupData.2.2.1 β ⟨root, J.2 hroot⟩ fun h => hβ ((congrArg Subtype.val h) ▸ hroot)
  · exact isLiftedLeviNormalizingPoint_of_positiveTorus hπ J (z l) (D.groupData.2.2.2.2.2.1 l)
      (fun root hroot => D.groupData.2.2.2.2.2.2.1 l ⟨root, J.2 hroot⟩)
      (D.central l) (D.project_torusLift ⟨z l, D.groupData.2.2.2.2.2.1 l⟩)

private theorem coverQuotientConstantTerm_cast {U V : SubgroupFunctor G} (h : U = V)
    (hU : IsClosed (adelicPoints F G U : Set A)) (hV : IsClosed (adelicPoints F G V : Set A))
    (l : adelicPoints F G U →* E) (f : E → ℂ) :
    coverQuotientConstantTerm hU l f = coverQuotientConstantTerm hV (h ▸ l) f := by
  subst V
  rfl

private theorem isUnipotentLift_cast {U V : SubgroupFunctor G} (h : U = V)
    (l : adelicPoints F G U →* E) (hl : IsUnipotentLift π σ _ l) :
    IsUnipotentLift π σ (adelicPoints F G V) (h ▸ l) := by
  subst V
  exact hl

include hπ hσ in
/-- A represented radical with the standard range gives the same constant term
as the standard radical of the covering family. -/
theorem coverSubgroupConstantTerm_eq_constantTerm {H : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] (u : H ⟶ G) [IsClosedImmersion u.hom.hom.left]
    (J : Idx) (h : SubgroupFunctor.range u = U[J])
    (l : adelicPoints F G (SubgroupFunctor.range u) →* E)
    (hl : IsUnipotentLift π σ _ l) (f : E → ℂ) :
    coverSubgroupConstantTerm u l f = j.constantTerm J f := by
  let l' : V[J] →* E := h ▸ l
  have hl' : IsUnipotentLift π σ V[J] l' := isUnipotentLift_cast h l hl
  obtain ⟨s, _, huniq⟩ := existsUnique_standardUnipotentLift hπ hσ 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic J.1 J.2
  have heq : l' = j.lift J := (huniq l' hl').trans (huniq (j.lift J) (j.isLift J)).symm
  calc
    _ = coverQuotientConstantTerm closed[J] l' f :=
      coverQuotientConstantTerm_cast h (isClosed_adelicPoints_range F G u) closed[J] l f
    _ = _ := congrArg (fun s => coverQuotientConstantTerm closed[J] s f) heq

private theorem constantTerm_top (f : E → ℂ) : j.constantTerm 𝓕.top f = f := by
  have hu : ∀ v : V[𝓕.top], v = 1 := by
    rw [← 𝓕.finsetIndex_simpleRootFinset]
    exact fun v => Subtype.ext (𝓕.coe_eq_one_of_mem_top v)
  let : IsClosed (V[𝓕.top] : Set A) := closed[𝓕.top]
  let : CompactSpace X[𝓕.top] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic 𝓕.top.1 𝓕.top.2
  let : IsProbabilityMeasure ν[𝓕.top] :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[𝓕.top]
  funext x
  unfold constantTerm coverQuotientConstantTerm
  simp_rw [hu, map_one, one_mul]
  rw [integral_const]
  simp [Measure.real_def]

variable {n : ℕ} {W : TopologicalSpace.Opens (Fin n → ℂ)}
  (X : CoverLocalFinitenessData E (simpleRelativeRoots 𝓕.i 𝓕.ν) r n W)

local notation "roots[" S "]" => (fun β : Δ => Subtype.val β ∈ Subtype.val (𝓕.finsetIndex S))

/-- The two groups of polynomial equations of the covering system imply
zero residuals for all folded components and orthant shifts. -/
def CoverSolutionResidualStatement : Prop :=
  have := ‹IsTopologicalGroup E›;
  IsFiniteCentralCovering π → ∀ (hs : IsRationalLift π σ), X.IsAdmissible π →
    ∀ (s : W) (f : E → ℂ), Continuous f → IsLeftInvariantUnder Λ f →
      (∀ α, IsCoverTranslationPolynomialSolution (D.a α) (X.D α s)
        (coverSubgroupConstantTerm (u α) (D.unipotentLift α) f)) →
      (∀ l, IsCoverTranslationPolynomialSolution (D.central l) (X.centralD l s) f) →
    ∀ (S : Finset (characterLattice 𝓕.T)) (ε : Fin r → Bool) (k : {β : Δ // ¬ roots[S] β} ⊕ Fin r),
      coverResidualFun (orthantShift D.a D.central roots[S] ε k) (X.dirCoeff roots[S] s ε k)
        (j.foldedComponent hs S f) = 0

set_option maxHeartbeats 650000 in
theorem coverSolutionResidual : j.CoverSolutionResidualStatement D X := by
  intro hπ hσ hX s f hf hΛ hroot hcent S ε k
  obtain ⟨ha, hz⟩ := isLiftedLeviNormalizingPoint_of_groupData hπ D
  rcases k with β | l
  · let Pβ : Idx := ⟨Δ \ {β.val.val}, sdiff_subset⟩
    have hβ : β.val.val ∉ Pβ.1 := fun h => h.2 rfl
    have hle : 𝓕.finsetIndex S ≤ Pβ := by
      intro root hS
      refine ⟨hS.2, fun h => β.2 ?_⟩
      change β.val.val ∈ (𝓕.finsetIndex S).val
      rwa [← Set.mem_singleton_iff.mp h]
    have hCT := hroot β.val
    rw [j.coverSubgroupConstantTerm_eq_constantTerm hπ hσ (u β.val) Pβ
      (D.groupData.1 β.val) (D.unipotentLift β.val) (D.isUnipotentLift β.val) f] at hCT
    have h := j.coverComponentEquation hπ hσ Pβ S hle (D.a β.val) (ha β.val Pβ hβ) (X.D β.val s)
      f hf hΛ hCT
    exact coverResidualFun_eq_zero_of_monic (hX.2.2.2.2.1 β.val s).1 (hX.2.2.2.2.1 β.val s).2 h
  · have hCT : IsCoverTranslationPolynomialSolution (D.central l) (X.centralD l s)
        (j.constantTerm 𝓕.top f) := by rw [j.constantTerm_top]; exact hcent l
    have h := j.coverComponentEquation hπ hσ 𝓕.top S (𝓕.le_top _) (D.central l) (hz l 𝓕.top)
      (X.centralD l s) f hf hΛ hCT
    obtain ⟨hmon, hdeg, h0⟩ := hX.2.2.2.2.2.2.1 l s
    change coverResidualFun (if ε l then D.central l else (D.central l)⁻¹)
      (fun q : Fin (X.centralDegree l) => if ε l then (X.centralD l s).coeff q else
        (X.centralD l s).coeff (X.centralDegree l - q) / (X.centralD l s).coeff 0)
      (j.foldedComponent hσ S f) = 0
    by_cases hε : ε l
    · simp only [hε, ↓reduceIte]
      exact coverResidualFun_eq_zero_of_monic hmon hdeg h
    · simp only [hε, Bool.false_eq_true, ↓reduceIte]
      exact coverResidualFun_inv_eq_zero hdeg h0 h

end CoverStandardRadicalLifts

end Langlands.Covering.CentralCover

import Langlands.Covering.CentralCoverTopologicalConstantTermComposition
import Langlands.Global.AdelicEisensteinParabolicRangeTransport
import Langlands.Global.AdelicRelativeCuspidalConstantTerm

/-! # Ambient constant terms of relatively cuspidal covering functions -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set Topology
open scoped CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover.CoverStandardRadicalLifts

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
open StandardParabolicFamily WeightedSiegel ConstantTermComposition StandardConstantTerm

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {𝓕 : StandardParabolicFamily F G}
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E}
  (j : CoverStandardRadicalLifts 𝓕 π σ)

local notation "A" => AdelicGroupPoints F G
local notation "Idx" => StandardIndex F G 𝓕.i 𝓕.ν
local notation "U[" P "]" => standardUnipotent 𝓕.i 𝓕.ν (Subtype.val P)
local notation "V[" P "]" => adelicPoints F G U[P]
local notation "rad[" P "]" => (𝓕.iU P ≫ 𝓕.p P)
local notation "Q[" P "]" => AdelicSubgroupPoints.RationalQuotient F G U[P]
local notation "P₀" => Standard.parabolicHom 𝓕.i 𝓕.ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F P₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ P₀)
local notation "Γ[" P "]" => AdelicSubgroupPoints.rationalSubgroup F G (SubgroupFunctor.range rad[P])

/-- The lift of the standard radical on the image of its representing inclusion. -/
def representedRadicalLift (P : Idx) :
    adelicPoints F G (SubgroupFunctor.range rad[P]) →* E :=
  (𝓕.range_radical_eq_standardUnipotent P).symm ▸ j.lift P

omit [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  [IsTopologicalGroup E] in
private theorem isUnipotentLift_transport {U V : SubgroupFunctor G} (h : U = V)
    {l : adelicPoints F G U →* E} (hl : IsUnipotentLift π σ _ l) :
    IsUnipotentLift π σ (adelicPoints F G V) (h ▸ l) := by
  subst V
  exact hl

omit [IsTopologicalGroup E] in
theorem isLift_representedRadicalLift (P : Idx) :
    IsUnipotentLift π σ _ (j.representedRadicalLift P) :=
  isUnipotentLift_transport (𝓕.range_radical_eq_standardUnipotent P).symm (j.isLift P)

omit [IsAffineHom G.X.hom] [TopologicalSpace E] [IsTopologicalGroup E] in
private theorem coverQuotientConstantTerm_transport {U V : SubgroupFunctor G} (h : U = V)
    (hU : IsClosed (adelicPoints F G U : Set A)) (hV : IsClosed (adelicPoints F G V : Set A))
    (l : adelicPoints F G V →* E) (f : E → ℂ) :
    coverQuotientConstantTerm hU (h.symm ▸ l) f = coverQuotientConstantTerm hV l f := by
  subst V
  rfl

omit [IsTopologicalGroup E] in
theorem coverSubgroupConstantTerm_representedRadicalLift (P : Idx) (f : E → ℂ) :
    coverSubgroupConstantTerm rad[P] (j.representedRadicalLift P) f = j.constantTerm P f :=
  coverQuotientConstantTerm_transport (𝓕.range_radical_eq_standardUnipotent P)
    (isClosed_adelicPoints_range F G rad[P])
    (isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν P.val) (j.lift P) f

omit [IsTopologicalGroup E] in
/-- Invariance under the rational minimal parabolic supplies the rational invariance
used by the represented radical's quotient integral. -/
theorem representedRadicalLift_rational_invariant (P : Idx) {f : E → ℂ}
    (hf : IsLeftInvariantUnder Λ f) (q : Γ[P]) (x : E) :
    f (j.representedRadicalLift P q.val * x) = f x := by
  let B : Idx := ⟨∅, empty_subset _⟩
  have hEqRange : SubgroupFunctor.range P₀ = SubgroupFunctor.range (𝓕.p B) :=
    (Standard.isRepresentedBy_parabolicHom 𝓕.i 𝓕.ν ∅).2.trans (𝓕.isCompatible B).parabolic_eq.symm
  have hΓ : ΓP = rationalImage F (𝓕.p B) := by
    change (AdelicGroupPoints.rationalSubgroup F _).map
      (AdelicGroupPoints.map F _ G P₀).toMonoidHom = _
    rw [← rationalImage_eq_map, rationalImage_eq_of_range_eq _ _ hEqRange]
  have hq : q.val.val ∈ ΓP := by
    rw [hΓ]
    exact 𝓕.radical_rationalImage_le_minimalParabolic P
      ((mem_rationalSubgroup_range_iff rad[P] q.val).mp q.property)
  exact hf _ ⟨⟨q.val.val, hq⟩,
    ((j.isLift_representedRadicalLift P).rational q.val
      (parabolicPrincipalSubgroup_le F P₀ hq)).symm⟩ x

omit [IsTopologicalGroup E] in
private theorem constantTerm_eq_self_of_invariant (P : Idx) {f : E → ℂ}
    (hf : IsLeftInvariantUnder (j.lift P).range f) : j.constantTerm P f = f := by
  let closed := isClosed_adelicPoints_standardUnipotent F G 𝓕.i 𝓕.ν P.val
  let : IsClosed (V[P] : Set A) := closed
  let : CompactSpace Q[P] := compactSpace_standardUnipotent F G 𝓕.i 𝓕.ν
    𝓕.connectedReductive 𝓕.maximalSplit 𝓕.generic P.val P.property
  let : IsProbabilityMeasure (normalizedRationalQuotientHaarMeasure F G U[P]) :=
    normalizedRationalQuotientHaarMeasure_isProbabilityMeasure F G U[P]
  funext x
  change (∫ q : Q[P], f (j.lift P (Quotient.out q) * x)
    ∂normalizedRationalQuotientHaarMeasure F G U[P]) = f x
  have he (q : Q[P]) : f (j.lift P (Quotient.out q) * x) = f x :=
    hf _ ⟨_, rfl⟩ x
  simp_rw [he]
  simp

/-- On a finite central covering with a rational splitting and compatible radical lifts,
a continuous function invariant under the lifted rational minimal parabolic and the
lifted adelic radical of its standard index has the following vanishing. If it is
relatively cuspidal at that index, its ambient maximal constant term vanishes for
each omitted simple root of the Levi index. -/
def CoverRelativeCuspidalConstantTermStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  IsFiniteCentralCovering π → IsRationalLift π σ →
  ∀ (P : Idx) {α : characterLattice 𝓕.T}, α ∈ P.val →
  ∀ (f : E → ℂ), Continuous f →
    IsLeftInvariantUnder Λ f → IsLeftInvariantUnder (j.lift P).range f →
    j.IsCuspidalAlong P f →
    coverSubgroupConstantTerm rad[𝓕.omitSimpleRoot α]
      (j.representedRadicalLift (𝓕.omitSimpleRoot α)) f = 0

theorem coverRelativeCuspidalConstantTerm : j.CoverRelativeCuspidalConstantTermStatement := by
  intro hπ hσ P α hα f hf hfΛ hfU hcusp
  let M := 𝓕.omitSimpleRoot α
  have hproper : 𝓕.interIndex M P < P := by
    refine lt_of_le_of_ne (𝓕.interIndex_le_right M P) fun h => ?_
    have ha : α ∈ (𝓕.interIndex M P).val := h.symm ▸ hα
    exact ha.1.2 rfl
  rw [j.coverSubgroupConstantTerm_representedRadicalLift]
  calc
    j.constantTerm M f = j.constantTerm M (j.constantTerm P f) :=
      congrArg (j.constantTerm M) (j.constantTerm_eq_self_of_invariant P hfU).symm
    _ = j.constantTerm (𝓕.interIndex M P) f :=
      j.coverTopologicalStandardConstantTermComposition hπ hσ M P f hf hfΛ
    _ = 0 := hcusp _ hproper

end Langlands.Covering.CentralCover.CoverStandardRadicalLifts

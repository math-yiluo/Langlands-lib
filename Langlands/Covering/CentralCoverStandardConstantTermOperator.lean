import Langlands.Analysis.FundamentalDomainConstantTermInvariance
import Langlands.Covering.CentralCoverUnipotentConjugation
import Langlands.Covering.CentralCoverWeightedChamberLocalIntegrability
import Langlands.Global.AdelicLocalFinitenessSiegelFrame
import Langlands.Global.AdelicStandardConstantTermOperator

/-! # Weighted folded constant terms on a finite central covering -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory MeasureTheory Set
open scoped CategoryTheory.MonObj ENNReal

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global AdelicGroupPoints AdelicSubgroupPoints
  StandardConstantTerm Langlands.Analysis.FibreAverage LeftCosetSpace WeightedSiegel

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffine G.X.left]
  [LocallyOfFiniteType G.X.hom] {T : CommGroupScheme (Spec (CommRingCat.of F))}
  (i : T.toGrp ⟶ G) (ν : cocharacterLattice T)
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} (hπ : IsFiniteCentralCovering π)
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (hσ : IsRationalLift π σ)

private local instance : MeasurableSpace E := borel E
private local instance : BorelSpace E := ⟨rfl⟩

local notation "A" => AdelicGroupPoints F G
local notation "p₀" => Standard.parabolicHom i ν ∅
local notation "ΓP" => parabolicPrincipalSubgroup F p₀
local notation "Λ" => MonoidHom.range (parabolicRationalLift σ p₀)
local notation "D" => fundamentalDomain ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)
local notation "D̃" => π ⁻¹' D
local notation "U[" J "]" => standardUnipotent i ν J
local notation "V[" J "]" => adelicPoints F G U[J]

omit [TopologicalSpace E] [IsTopologicalGroup E] in
include hσ in
private theorem liftedDomain_unique (x : E) : ∃! l : Λ, l.val * x ∈ D̃ :=
  existsUnique_mul_mem_preimage (s := parabolicRationalLift σ p₀)
    (fun q => hσ ((Subgroup.inclusion (parabolicPrincipalSubgroup_le F p₀)) q))
    (fundamentalDomain_unique ΓP (isDiscrete_parabolicPrincipalSubgroup F p₀)) x

/-- Haar measure on the inverse image of the minimal rational parabolic domain,
with a density pulled back from the adelic group. -/
def coverStandardWeightedHaar (W : A → ℝ≥0∞) : Measure E :=
  ((coverHaarMeasure hπ).restrict D̃).withDensity (W ∘ π)

/-- Fold by the lifted rational minimal parabolic and take the normalized
average along the lifted standard radical. -/
def coverStandardFoldConstantTerm {J : Set (characterLattice T)} (j : V[J] →* E)
    (f : E → ℂ) : E → ℂ :=
  letI : LocallyCompactSpace V[J] := (isClosed_adelicPoints_standardUnipotent F G i ν J).locallyCompactSpace
  foldConstantTerm Λ D̃ (liftedDomain_unique i ν hσ) j Measure.haar
    (ConstantTermAverage.rationalFundamentalDomain F G U[J]) f

/-- The folded standard constant term along a lifted radical gives a contraction
on the weighted frame. Its pointwise formula is invariant under the lifted
rational minimal parabolic and the lifted radical. -/
def CoverStandardConstantTermOperatorStatement : Prop :=
  IsConnectedReductive G → IsMaximalSplitTorus i → IsGenericCocharacter i ν →
  ∀ (J : Set (characterLattice T)), J ⊆ simpleRelativeRoots i ν →
  ∀ (j : V[J] →* E), IsUnipotentLift π σ V[J] j →
  ∀ (W : A → ℝ≥0∞), Measurable W →
    (∀ l ∈ minimalParabolicImage F G i ν, ∀ x, W (l * x) = W x) →
    (∀ w : V[J], ∀ x, W (w.val * x) = W x) →
  let μW := coverStandardWeightedHaar i ν hπ W
  ∃ Tct : Lp ℂ 2 μW →L[ℂ] Lp ℂ 2 μW,
    ‖Tct‖ ≤ 1 ∧
    (∀ (b : Lp ℂ 2 μW) (f : E → ℂ), Measurable f → f =ᵐ[μW] b →
      Tct b =ᵐ[μW] coverStandardFoldConstantTerm i ν hσ j f) ∧
    ∀ f : E → ℂ,
      IsLeftInvariantUnder Λ (coverStandardFoldConstantTerm i ν hσ j f) ∧
      IsLeftInvariantUnder j.range (coverStandardFoldConstantTerm i ν hσ j f)

theorem coverStandardConstantTermOperator : CoverStandardConstantTermOperatorStatement i ν hπ hσ := by
  intro hG hi hν J hJ j hj W hW hWΛ hWV μW
  let := hπ.t2Space
  let := hπ.locallyCompactSpace
  let := hπ.secondCountableTopology
  let := isHaarMeasure_coverHaarMeasure hπ
  let hClosed : IsClosed (V[J] : Set A) := isClosed_adelicPoints_standardUnipotent F G i ν J
  let : LocallyCompactSpace V[J] := hClosed.locallyCompactSpace
  let : CompactSpace (AdelicSubgroupPoints.RationalQuotient F G U[J]) :=
    compactSpace_standardUnipotent F G i ν hG hi hν J hJ
  let μE := coverHaarMeasure hπ
  let μV : Measure V[J] := Measure.haar
  let : μV.IsMulRightInvariant := haar_isMulRightInvariant_of_compactRationalQuotient F G U[J]
  let : μV.IsInvInvariant := ConstantTermAverage.isInvInvariant_of_isMulRightInvariant μV
  let Γ := AdelicSubgroupPoints.rationalSubgroup F G U[J]
  let hΓ := isDiscrete_rationalSubgroup F G U[J]
  let C := ConstantTermAverage.rationalFundamentalDomain F G U[J]
  let Λ₀ := minimalParabolicImage F G i ν
  let s := parabolicRationalLift σ p₀
  have hs (q : ΓP) : π (s q) = q.val :=
    hσ ((Subgroup.inclusion (parabolicPrincipalSubgroup_le F p₀)) q)
  let : Countable ΓP := countable_of_isDiscrete _ (isDiscrete_parabolicPrincipalSubgroup F p₀)
  let : Countable Λ := s.rangeRestrict_surjective.countable
  let : Countable Γ := countable_of_isDiscrete _ hΓ
  have hΛ₀ : ΓP = Λ₀ := WeightedSiegel.parabolicPrincipalSubgroup_eq_minimalParabolicImage F i ν
  let pΛ (l : Λ) : Λ₀ := ⟨π l.val, by
    rw [← hΛ₀]
    obtain ⟨q, hq⟩ := l.property
    rw [← hq, hs]
    exact q.property⟩
  have hsub := rationalSubgroup_standardUnipotent_le F G i ν (hG := hG) (hi := hi) (hν := hν) J hJ
  have hΓc := conj_rationalSubgroup_standardUnipotent F G i ν (hG := hG) (hi := hi) (hν := hν) J hJ
  have hnorm := conj_adelicPoints_standardUnipotent F G i ν (hG := hG) (hi := hi) (hν := hν) J hJ
  have hΓj (w : V[J]) (hw : w ∈ Γ) : j w ∈ Λ := by
    have hwP : w.val ∈ ΓP := by rw [hΛ₀]; exact hsub w hw
    exact ⟨⟨w.val, hwP⟩, (hj.rational w (parabolicPrincipalSubgroup_le F p₀ hwP)).symm⟩
  let cj (l : Λ) := ConstantTermAverage.conjEquiv F G U[J] Λ₀ hnorm (pΛ l)
  have hpow : Function.Surjective (fun w : V[J] => w ^ Nat.card π.ker) := by
    let : Finite π.ker := hπ.finite_ker.to_subtype
    let jU := Standard.unipotentHom i ν J
    let : IsClosedImmersion jU.hom.hom.left := Standard.isClosedSubgroup_unipotentHom i ν J
    let : IsAffine (Standard.unipotentScheme i ν J).X.left :=
      isAffine_of_isAffineHom jU.hom.hom.left
    let : Smooth (Standard.unipotentScheme i ν J).X.hom := smooth_standardUnipotentScheme i ν hG hi hν J hJ
    rw [standardUnipotent_eq_range F G i ν J]
    exact pow_surjective_adelicImage_of_isUnipotent jU
      (RepresentationGrowth.isUnipotent_standardUnipotentScheme F G T i ν hG hi hν J hJ)
      inferInstance _ Nat.card_pos
  have hcj (l : Λ) (w : V[J]) : j (cj l w) = l.val * j w * l.val⁻¹ := by
    let j₁ := j.comp (cj l).toMonoidHom
    let j₂ := (MulAut.conj l.val).toMonoidHom.comp j
    have heq : π.comp j₁ = π.comp j₂ := by
      apply MonoidHom.ext
      intro z
      change π (j (cj l z)) = π (l.val * j z * l.val⁻¹)
      rw [hj.lift, map_mul, map_mul, map_inv, hj.lift]
      rfl
    exact DFunLike.congr_fun (hπ.eq_of_comp_eq_of_power_surjective hpow heq) w
  have hcΓ (l : Λ) (w : V[J]) (hw : w ∈ Γ) : cj l w ∈ Γ :=
    (ConstantTermAverage.mem_rationalSubgroup_conjEquiv_iff F G U[J] Λ₀ ⟨hsub, hΓc⟩
      hnorm (pΛ l) w).mp hw
  have hcμ (l : Λ) : MeasurePreserving (cj l) μV μV :=
    ConstantTermAverage.measurePreserving_conjEquiv F G U[J] Λ₀ ⟨hsub, hΓc⟩ hnorm (pΛ l)
  have hC : IsFundamentalDomain Γ C μV := LeftCosetSpace.isFundamentalDomain Γ hΓ _
  have hDm : MeasurableSet D̃ := (measurableSet_fundamentalDomain ΓP
    (isDiscrete_parabolicPrincipalSubgroup F p₀)).preimage hπ.isCoveringMap.continuous.measurable
  have hjinj : Function.Injective j := fun w z h => Subtype.ext (by rw [← hj.lift w, ← hj.lift z, h])
  have hWm : Measurable (W ∘ π) := hW.comp hπ.isCoveringMap.continuous.measurable
  have hWσ (l : Λ) (x : E) : (W ∘ π) (l.val * x) = (W ∘ π) x := by
    simpa only [Function.comp_apply, map_mul] using hWΛ (pΛ l).val (pΛ l).property (π x)
  have hWj (w : V[J]) (x : E) : (W ∘ π) (j w * x) = (W ∘ π) x := by
    simpa only [Function.comp_apply, map_mul, hj.lift] using hWV w (π x)
  obtain ⟨Uct, hnormUct, hUct⟩ := foldConstantTermOperator μE Λ D̃ hDm (liftedDomain_unique i ν hσ)
    j hj.continuous.measurable hjinj Γ hΓj (fun l w => cj l w) hcj hcΓ μV hcμ C
    (measurableSet_fundamentalDomain Γ hΓ) hC (EisensteinConstantTerm.haar_fundamentalDomain_ne_zero U[J])
    (EisensteinConstantTerm.haar_fundamentalDomain_ne_top U[J]) (W ∘ π) hWm hWσ hWj
  refine ⟨Uct, hnormUct, fun b f hf hfb => hUct b hf hfb, fun f => ⟨?_, ?_⟩⟩
  · intro l hl x
    exact (foldConstantTermInvariance Λ D̃ (liftedDomain_unique i ν hσ)
      j hjinj Γ hΓj (fun l w => cj l w) hcj hcΓ μV hcμ C hC f x).1 ⟨l, hl⟩
  · rintro l ⟨w, rfl⟩ x
    exact (foldConstantTermInvariance Λ D̃ (liftedDomain_unique i ν hσ)
      j hjinj Γ hΓj (fun l w => cj l w) hcj hcΓ μV hcμ C hC f x).2 w

end Langlands.Covering.CentralCover

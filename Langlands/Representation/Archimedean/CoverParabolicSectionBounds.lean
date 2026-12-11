import Langlands.Representation.Archimedean.CoverParabolicFactorization
import Langlands.Representation.Archimedean.CoverInducedSectionGrowth
import Langlands.Representation.Archimedean.CoverInducedSectionFiniteBound

/-! # Compact-set control of normalized sections -/

set_option autoImplicit false

noncomputable section

namespace Langlands.Archimedean

open Filter Function Langlands.RealReductive
open scoped _root_.Topology

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type*} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G}
  {E : Type*} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  (p : E →* G) (P : ParabolicPair R) (hp : IsFiniteCentralCover p)
  {W : Type*} [NormedAddCommGroup W] [NormedSpace ℂ W]
  (τ : P.coverM p →* (W →L[ℂ] W)) (ν : P.ComplexDual)
  [CompactSpace ↥(R.coverMaximalCompact p)]

local notation "γ" => R.coverOneParameter p
local notation "K" => R.coverMaximalCompact p

include hp in
/-- On each ambient compact set, the norms of normalized sections with
isometric coefficients are bounded by a fixed multiple of their compact
supremum norms. -/
theorem exists_norm_coverInducedSection_le_on_isCompact
    (hτ : ∀ m v, ‖τ m v‖ = ‖v‖) {B : Set E} (hB : IsCompact B) :
    ∃ C ≥ (0 : ℝ), ∀ (F : P.inducedSmooth p τ ν) (g : E), g ∈ B →
      ‖F.val g‖ ≤ C * ‖coverInducedSectionRightWord p P τ ν [] F‖ := by
  let f (z : K × P.coverContractingParabolic p) := (z.1 : E) * (z.2 : E)
  let H (z : K × P.coverContractingParabolic p) := P.coverParabolicSplitCoordinate p z.2
  let weight (z : K × P.coverContractingParabolic p) :=
    Complex.exp (-(ν (H z) + (P.rho (H z) : ℂ)))
  have hH : Continuous H := (P.continuous_coverParabolicSplitCoordinate p hp).comp continuous_snd
  have hν : Continuous (ν : P.splitPart → ℂ) :=
    (show P.splitPart →ₗ[ℝ] ℂ from ν).toContinuousLinearMap.continuous
  have hρ : Continuous (P.rho : P.splitPart → ℝ) :=
    P.rho.toContinuousLinearMap.continuous
  have hw : Continuous weight :=
    Complex.continuous_exp.comp (((hν.comp hH).add (Complex.continuous_ofReal.comp
      (hρ.comp hH))).neg)
  have hc : IsCompact (f ⁻¹' B) := (P.isProperMap_coverCompact_mul_parabolic p hp).isCompact_preimage hB
  obtain ⟨C, hC⟩ := hc.exists_bound_of_continuousOn hw.continuousOn
  refine ⟨max C 0, le_max_right _ _, fun F g hg => ?_⟩
  obtain ⟨k, s, hks⟩ := P.exists_coverCompact_mul_parabolic p hp g
  obtain ⟨m, n, hmn⟩ := P.exists_coverMAN p hp s
  have hg' : g = (k : E) * (m : E) * P.coverA p (H (k, s)) * (n : E) := by
    simpa only [H, mul_assoc] using hks.trans (congrArg (fun s' : E => (k : E) * s') hmn)
  have hmem : (k, s) ∈ f ⁻¹' B := by
    change (k : E) * (s : E) ∈ B
    rwa [← hks]
  calc
    ‖F.val g‖ = ‖weight (k, s)‖ * ‖F.val (k : E)‖ := by
      rw [hg', F.property.2, norm_smul, hτ]
    _ ≤ max C 0 * ‖coverInducedSectionRightWord p P τ ν [] F‖ :=
      mul_le_mul ((hC _ hmem).trans (le_max_left _ _))
        ((coverInducedSectionRightWord p P τ ν [] F).norm_coe_le_norm k)
        (norm_nonneg _) (le_max_right _ _)

variable [CompleteSpace W]

include hp in
/-- Left Lie differentiation is continuous for the compact right derivative
topology. Its right words are obtained by substituting the adjoint of the
inverse base point into the first right direction. -/
theorem continuous_coverInducedSectionLeftDerivative (X : R.lieAlgebra) :
    Continuous[coverInducedSectionTopology p P τ ν, coverInducedSectionTopology p P τ ν]
      (coverInducedSectionLeftDerivative p P τ (hp := hp) (ν := ν) X) := by
  let S := ↥(P.inducedSmooth p τ ν)
  let : TopologicalSpace S := coverInducedSectionTopology p P τ ν
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  apply (continuous_coverInducedSectionTopology_iff p P τ).mpr
  intro w
  apply ContinuousMap.continuous_of_continuous_uncurry
  let D (z : S × K) (u : List ↥R.lieAlgebra) :=
    iteratedRightDerivative γ u z.1.val
  have hD (u : List ↥R.lieAlgebra) : Continuous (fun z : S × K => D z u z.2.val) :=
    ((continuous_coverInducedSectionRightWord p P τ ν u).comp continuous_fst).eval continuous_snd
  have hAd (Y : R.lieAlgebra) :
      Continuous (fun z : S × K => R.adjoint (p (z.2.val⁻¹)) Y) :=
    (continuous_coverAdjoint R p hp Y).comp (continuous_subtype_val.comp continuous_snd).inv
  have h := continuous_coverRightWords_substitution R p hp D
    (fun z => (sectionRightWord_spec p P τ z.1).1)
    (fun z => (sectionRightWord_spec p P τ z.1).2) hD
    (fun Y (z : S × K) => R.adjoint (p (z.2.val⁻¹)) Y) hAd [X] [] w
  change Continuous (fun z : S × K => iteratedRightDerivative γ w
    (coverInducedSectionLeftDerivative p P τ (hp := hp) X z.1).val z.2.val)
  simpa only [iteratedRightDerivative_coverInducedSectionLeftDerivative,
    List.nil_append, List.map_cons, List.map_nil, List.cons_append, D] using h

include hp in
/-- The compact right derivative topology controls the supremum norm of
each right derivative on any ambient compact set. -/
theorem continuous_coverInducedSectionRightWord_on_isCompact
    (hτ : ∀ m v, ‖τ m v‖ = ‖v‖) {B : Set E} (hB : IsCompact B) (w : List ↥R.lieAlgebra) :
    Continuous[coverInducedSectionTopology p P τ ν, inferInstance]
      (coverInducedSectionRightWordAlong p P τ (j := ((↑) : B → E))
        continuous_subtype_val ν w) := by
  let S := ↥(P.inducedSmooth p τ ν)
  let : TopologicalSpace S := coverInducedSectionTopology p P τ ν
  let : T2Space G := R.t2Space
  let : T2Space E := hp.t2Space
  let : CompactSpace B := isCompact_iff_compactSpace.mp hB
  induction w with
  | nil =>
      let A := coverInducedSectionRightWordAlong p P τ (j := ((↑) : B → E))
        continuous_subtype_val ν []
      change Continuous A
      let : IsTopologicalAddGroup S :=
        (isInducing_coverInducedSectionWordMap p P τ ν).isTopologicalAddGroup
          (coverInducedSectionWordMap p P τ ν)
      refine continuous_of_continuousAt_zero A ?_
      obtain ⟨C, hC, hbound⟩ := exists_norm_coverInducedSection_le_on_isCompact p P hp τ ν hτ hB
      have hb (F : S) : ‖A F‖ ≤ C * ‖coverInducedSectionRightWord p P τ ν [] F‖ :=
        ((A F).norm_le (mul_nonneg hC (norm_nonneg _))).mpr fun g => hbound F g g.property
      rw [ContinuousAt, map_zero, tendsto_zero_iff_norm_tendsto_zero]
      apply squeeze_zero (fun _ => norm_nonneg _) hb
      have hc : Continuous (fun F : S => C * ‖coverInducedSectionRightWord p P τ ν [] F‖) :=
        continuous_const.mul (continuous_coverInducedSectionRightWord p P τ ν []).norm
      simpa only [map_zero, norm_zero, mul_zero] using hc.continuousAt (x := (0 : S)).tendsto
  | cons X w ih =>
      apply ContinuousMap.continuous_of_continuous_uncurry
      let b := Module.finBasis ℝ ↥R.lieAlgebra
      have hAd (i : Fin (Module.finrank ℝ ↥R.lieAlgebra)) :
          Continuous (fun z : S × B => b.equivFun (R.adjoint (p z.2.val) X) i) :=
        (continuous_apply i).comp (b.equivFun.toContinuousLinearEquiv.continuous.comp
          ((continuous_coverAdjoint R p hp X).comp (continuous_subtype_val.comp continuous_snd)))
      have hD (i : Fin (Module.finrank ℝ ↥R.lieAlgebra)) :
          Continuous (fun z : S × B => iteratedRightDerivative γ w
            (coverInducedSectionLeftDerivative p P τ (hp := hp) (b i) z.1).val z.2.val) :=
        (ih.comp ((continuous_coverInducedSectionLeftDerivative p P hp τ ν (b i)).comp
          continuous_fst)).eval continuous_snd
      change Continuous (fun z : S × B => iteratedRightDerivative γ (X :: w) z.1.val z.2.val)
      simp_rw [sectionRightWord_eq_sum_left p P τ hp b]
      exact continuous_finsetSum _ fun i _ => (hAd i).smul (hD i)

/-- The continuous linear coordinate of a right word on a compact ambient
subset, with the compact right derivative topology on the section space. -/
def coverInducedSectionRightWordOnCompact
    (hτ : ∀ m v, ‖τ m v‖ = ‖v‖) {B : Set E} (hB : IsCompact B) (w : List ↥R.lieAlgebra) :
    let : TopologicalSpace ↥(P.inducedSmooth p τ ν) := coverInducedSectionTopology p P τ ν
    P.inducedSmooth p τ ν →L[ℂ] C(B, W) := by
  intro
  exact ⟨coverInducedSectionRightWordAlong p P τ continuous_subtype_val ν w,
    continuous_coverInducedSectionRightWord_on_isCompact p P hp τ ν hτ hB w⟩

end Langlands.Archimedean

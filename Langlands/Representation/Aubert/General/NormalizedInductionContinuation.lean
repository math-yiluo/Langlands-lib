import Langlands.Representation.Aubert.General.NormalizedInductionUnitarity
import Langlands.Representation.Classification.ExponentFamily
import Langlands.Representation.Smooth.Admissibility.EquivalenceProof
import Langlands.Representation.Unitary.UnitarizabilityContinuationProof

/-! # Unitarity continuation for normalized induction from a compact quotient -/

noncomputable section

namespace Langlands.Aubert.General

open MeasureTheory Induction PadicField.TopologicalData
open scoped NNReal

universe uG uV

variable {G : Type uG} [Group G] [TopologicalSpace G]
  [LocallyCompactSpace G] [NonarchimedeanGroup G] [T2Space G]
  [MeasurableSpace G] [BorelSpace G] {P M U : Subgroup G}
  (h : IsSemidirectDecomposition P M U) (hU : IsClosed (U : Set G))
  (hP : IsClosed (P : Set G)) [LocallyCompactSpace P] [CompactSpace (LeftQuotient P)]
  (hG : ∀ g : G, Measure.modularCharacter g = 1)
  (hδ : ∀ q : P, Measure.modularCharacter q =
    (HaarModulus.closedRestrictCharacter U hU P h.le_normalizer q : ℝ≥0))
  (A : SmoothRep.{0, uG, uV} ℂ M) (b : InvariantPositiveForm A.representation)
  (H : IwasawaHeight P)

include hP hG hδ b in
/-- On a connected parameter set containing zero, an admissible irreducible family of
normalized inductions is unitarizable if each member maps nontrivially to its opposite. -/
theorem normalizedInduction_unitarizable_of_opposite_power_map
    (J : Set ℝ) (hJ : IsPreconnected J) (h0 : 0 ∈ J) :
    let τ := inducingRepresentation h hU A
    let I := fun s => smoothInduced P (realPowerTwist H.modulus s τ)
    (∀ s ∈ J, IsAdmissible (I s)) → (∀ s ∈ J, (I s).IsIrreducible) →
    (∀ s ∈ J, ∃ (f : (I s).IntertwiningMap (I (-s))) (v : SmoothFunctions P (realPowerTwist H.modulus s τ)),
      f v ≠ 0) →
    ∀ s ∈ J, IsUnitarizable (I s) := by
  intro τ I ha hi ho
  let W := SmoothFunctions P τ
  let π := fun s => H.family τ s
  let e (s : ℝ) : (π s).Equiv (I s) := H.familyEquiv τ s
  let hmeasure := exists_compactQuotient_measure hG P hP
  let μ := Classical.choose hmeasure
  have hpos := (Classical.choose_spec hmeasure).1
  have hscalar := (Classical.choose_spec hmeasure).2
  have hpair (f j : W) (g : G) :
      Integrable (fun k : (⊤ : Subgroup G) => b.inner (eval P τ f ((k : G) * g))
        (eval P τ j ((k : G) * g))) μ ∧
      (∫ k : (⊤ : Subgroup G), b.inner (eval P τ f ((k : G) * g))
        (eval P τ j ((k : G) * g)) ∂μ) =
        ∫ k : (⊤ : Subgroup G), b.inner (eval P τ f k) (eval P τ j k) ∂μ := by
    apply hscalar (fun x => b.inner (eval P τ f x) (eval P τ j x))
      (pairing_isLocallyConstant P τ b.toInnerProductCore f j)
    intro q x
    rw [normalizedInduction_pairing_covariant h hU A b f j q x, hδ q]
  let c := (integralInvariantPositiveForm_of_pos P τ b.toInnerProductCore ⊤ μ hpos hpair).toInnerProductCore
  have hc (s : ℝ) (g : G) (v w : W) : c.inner (π s g v) (π (-s) g w) = c.inner v w := by
    have hpt : (fun k : (⊤ : Subgroup G) => b.inner (eval P τ (π s g v) k)
        (eval P τ (π (-s) g w) k)) =
        fun k : (⊤ : Subgroup G) => b.inner (eval P τ v ((k : G) * g)) (eval P τ w ((k : G) * g)) :=
      funext fun k => H.inner_eval_family_neg b.toInnerProductCore τ s g v w (k : G)
    change (∫ k : (⊤ : Subgroup G), b.inner (eval P τ (π s g v) k)
      (eval P τ (π (-s) g w) k) ∂μ) = _
    rw [hpt]
    exact (hpair v w g).2
  let b₀ : InvariantPositiveForm (π 0) :=
    { c with invariant := fun g v w => by simpa only [neg_zero] using hc 0 g v w }
  have hip (s : ℝ) (hs : s ∈ J) : (π s).IsIrreducible :=
    (isIrreducible_iff_of_equiv (e s)).mpr (hi s hs)
  have hform (s : ℝ) (hs : s ∈ J) :
      ∃ B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ, B ≠ 0 ∧
        ∀ g v w, B (π s g v) (π s g w) = B v w := by
    obtain ⟨f, v, hv⟩ := ho s hs
    let F : (π s).IntertwiningMap (π (-s)) :=
      (e (-s)).symm.toIntertwiningMap.comp (f.comp (e s).toIntertwiningMap)
    let v₀ := (e s).symm v
    have hv₀ : F v₀ ≠ 0 := by
      change (e (-s)).symm (f ((e s) ((e s).symm v))) ≠ 0
      rw [Representation.Equiv.apply_symm_apply]
      exact fun he => hv ((e (-s)).symm.toLinearEquiv.injective (he.trans (map_zero _).symm))
    refine ⟨pairingSesquilinear c F.toLinearMap, ?_, ?_⟩
    · intro he
      have hz := congrArg (fun B : W →ₗ⋆[ℂ] W →ₗ[ℂ] ℂ => B (F v₀) v₀) he
      simp only [pairingSesquilinear_apply, LinearMap.zero_apply] at hz
      exact hv₀ (c.definite (F v₀) hz)
    · intro g x y
      change c.inner (π s g x) (F (π s g y)) = c.inner x (F y)
      rw [F.isIntertwining]
      exact hc s g x (F y)
  have hu := unitarizabilityContinuation G W π J H.compactSubgroup H.isCompact hJ
    (fun s _ t _ k hk => H.family_apply_eq_of_mem τ s t hk)
    (fun s hs => isAdmissible_of_equiv (e s).symm (ha s hs)) hip hform
    (fun g v ℓ => (H.continuous_family_apply τ g v ℓ).continuousOn) 0 h0 ⟨b₀⟩
  intro s hs
  exact (isUnitarizable_iff_of_equiv (e s)).mp (hu s hs)

end Langlands.Aubert.General

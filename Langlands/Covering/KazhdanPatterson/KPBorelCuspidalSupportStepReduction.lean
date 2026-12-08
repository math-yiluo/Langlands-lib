import Langlands.Covering.KazhdanPatterson.KPEisensteinCuspidalComponentReduction
import Langlands.Covering.GenuineBlockConstantTerm

/-!
# Detection by cuspidal components on Kazhdan–Patterson covers, from its induction step

This module states the induction step of Mœglin–Waldspurger's Proposition I.3.4 for smooth
metaplectic forms on the adelic cover of a Kazhdan–Patterson cocycle datum, and proves that it
implies `KPBorelCuspidalSupportDetectionStatement`.

* `KPBlockConstantTermCuspidalStepStatement`: let `φ` be a smooth metaplectic form and `P` a
  block shape other than the Borel shape. If the constant terms `blockConstantTerm` of `φ` along
  all block shapes strictly finer than `P` vanish and the cuspidal component of `φ` along `P`
  vanishes (`KPHasVanishingCuspidalComponent`), then the constant term of `φ` along `P` vanishes.
* `kpBorelCuspidalSupportDetection_of_step`: the step implies the detection statement, by
  induction over the sets of cuts.

See the paired Markdown.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open Filter Set Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField
open NormalizedTwoCocycle.Extension (projection)

attribute [local instance] trivialCoefficientAction

universe u w

/-- The induction step of Mœglin–Waldspurger I.3.4 on a Kazhdan–Patterson cover. For a smooth
metaplectic form `φ` and a block shape `P` other than the Borel shape, if the constant terms
`blockConstantTerm U Q φ` vanish for every block shape `Q` whose set of cuts strictly contains
that of `P` (the standard parabolic subgroups strictly contained in that of `P`), and the
cuspidal component of `φ` along `P` vanishes (`KPHasVanishingCuspidalComponent`), then the
constant term `blockConstantTerm U P φ` vanishes. Here `U` is
`kpNumberFieldUnipotentLiftFamily`. -/
def KPBlockConstantTermCuspidalStepStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] [CompactSpace (AdeleQuotient K)] (n : ℕ) [NeZero n]
    (r : ℕ) (A : Type w) [CommGroup A] [Finite A]
    (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
      (kpNumberFieldTamePlaces (K := K) n) r) A)
    [∀ v, TopologicalSpace (D.localCocycle v).Extension]
    [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
    (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
    (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
    (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
    (ε : A →* ℂˣ) (φ : D.cocycle.Extension → ℂ) (P : BlockShape r),
    letI := D.adelicTopology
    IsKPSmoothMetaplecticForm D σ ε φ →
    P ≠ BlockShape.singletons r →
    (∀ Q : BlockShape r, P.cuts ⊂ Q.cuts →
      blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) Q φ = 0) →
    KPHasVanishingCuspidalComponent D hOpen hπ hA σ hσ P φ →
    blockConstantTerm (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) P φ = 0

/-- The induction step implies detection by the Borel constant term and the cuspidal
components. -/
theorem kpBorelCuspidalSupportDetection_of_step
    (hstep : KPBlockConstantTermCuspidalStepStatement.{u, w}) :
    KPBorelCuspidalSupportDetectionStatement.{u, w} := by
  intro K _ _ _ n _ r A _ _ D _ _ hOpen hπ hA σ hσ ε φ hφ hct hcusp
  let _ := D.adelicTopology
  let U := kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ
  -- Downward induction on the set of cuts: every constant term vanishes.
  have key : ∀ m : ℕ, ∀ P : BlockShape r, P.cutsᶜ.card = m → blockConstantTerm U P φ = 0 := by
    intro m
    induction m using Nat.strong_induction_on with
    | _ m ih =>
      intro P hm
      by_cases hP : P = BlockShape.singletons r
      · subst hP
        rw [blockConstantTerm_singletons]
        exact hct
      · refine hstep K n r A D hOpen hπ hA σ hσ ε φ P hφ hP (fun Q hQ => ?_) (hcusp P hP)
        refine ih Q.cutsᶜ.card ?_ Q rfl
        rw [← hm]
        exact Finset.card_lt_card (Finset.compl_ssubset_compl.mpr hQ)
  -- The shape without cuts has constant term `φ`.
  let P₀ : BlockShape r := (BlockShape.cutEquiv r).symm ∅
  have hP₀ : P₀.cuts = ∅ := BlockShape.cuts_cutEquiv_symm ∅
  have h := key _ P₀ rfl
  rwa [blockConstantTerm_of_cuts_eq_empty U hP₀] at h

end Langlands.KazhdanPatterson

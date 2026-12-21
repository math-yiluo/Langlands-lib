import Langlands.Stabilization.Geometric.Descent.CentralSemisimple
import Langlands.Stabilization.Geometric.CoefficientFamilies

/-! # The induction and the central cases of the elliptic comparison -/

noncomputable section

open CategoryTheory Langlands.Global
open scoped Classical

set_option autoImplicit false

universe u v w r

namespace Langlands.Stabilization.Geometric.Descent

variable {F : Type u} [Field F] [NumberField F] {G H Q : GlobalKGroup F}

section Comparison

variable (q : GlobalCentralExtension G Q) {ζ : q.globalKernel.Character}
    {S : Finset (Place F)} {T : GeometricTests ζ S} {D : DistributionBasis ζ S T}
    (C : CoefficientFamilies.{u,v,w,r} D)

/-- Both conclusions of Proposition 2.1 on the extended elliptic sets. -/
def NoncentralComparison : Prop :=
  (∀ γS ∈ C.ΓEell, D.admissibleΓ γS → ¬ CentralΓ q D γS → C.aEndEll γS = C.aEll γS) ∧
  ∀ h, ∀ δS ∈ C.ΔEell, D.admissibleΔE δS → ¬ CentralΔE q D δS →
    δS ∉ C.Δell → C.bEll h δS = 0

/-- The cases of Global Theorem 1 remaining after Proposition 2.1. -/
def CentralComparison : Prop :=
  (∀ γS ∈ C.ΓEell, D.admissibleΓ γS → CentralΓ q D γS → C.aEndEll γS = C.aEll γS) ∧
  ∀ h, ∀ δS ∈ C.ΔEell, D.admissibleΔE δS → CentralΔE q D δS →
    δS ∉ C.Δell → C.bEll h δS = 0

theorem ellipticComparison_iff :
    C.EllipticComparison ↔ NoncentralComparison q C ∧ CentralComparison q C := by
  constructor
  · rintro ⟨ha, hb⟩
    exact ⟨⟨fun a he hd _ => ha a he hd, fun h b he hd _ => hb h b he hd⟩,
      ⟨fun a he hd _ => ha a he hd, fun h b he hd _ => hb h b he hd⟩⟩
  · rintro ⟨⟨ha, hb⟩, ⟨ha', hb'⟩⟩
    constructor
    · intro a he hd
      by_cases hc : CentralΓ q D a
      · exact ha' a he hd hc
      · exact ha a he hd hc
    · intro h b he hd
      by_cases hc : CentralΔE q D b
      · exact hb' h b he hd hc
      · exact hb h b he hd hc

theorem NoncentralComparison.reduce (hn : NoncentralComparison q C) :
    C.EllipticComparison ↔ CentralComparison q C :=
  (ellipticComparison_iff q C).trans (and_iff_right hn)

end Comparison

/-- Strict comparison of derived dimensions on all components. -/
def StrictlySmaller (H G : GlobalKGroup F) : Prop :=
  ∀ (i : H.Index) (j : G.Index), (H.component i).derivedDimension < (G.component j).derivedDimension

/-- The equal-dimensional case is the quasi-split inner form itself.
The global twist includes the localizations of the enlarged family. -/
def QuasiSplitCase (H G : GlobalKGroup F) : Prop :=
  ¬ G.toMultipleGroup.IsQuasiSplit ∧ H.toMultipleGroup.IsQuasiSplit ∧
  (∀ (i : H.Index) (j : G.Index),
    (H.component i).derivedDimension = (G.component j).derivedDimension) ∧
  ∃ (t : GlobalQuasiSplitTwist G) (k : H.Index), Nonempty (t.star.G ≅ (H.component k).G)

/-- The two alternatives of the induction on p. 15 of Global descent formulas. -/
def InductionStep (H G : GlobalKGroup F) : Prop :=
  StrictlySmaller H G ∨ QuasiSplitCase H G

theorem InductionStep.smaller (h : InductionStep H G) : H.Smaller G := by
  intro i j
  rcases h with h | ⟨hG, hH, he, _⟩
  · exact Or.inl (h i j)
  · exact Or.inr ⟨he i j, hH, hG⟩

/-- A natural number decreasing under both alternatives. -/
def inductionRank (G : GlobalKGroup F) : ℕ :=
  2 * (G.component (Classical.choice G.nonempty)).derivedDimension +
    if G.toMultipleGroup.IsQuasiSplit then 0 else 1

theorem InductionStep.rank_lt (h : InductionStep H G) : inductionRank H < inductionRank G := by
  have hh := h.smaller (Classical.choice H.nonempty) (Classical.choice G.nonempty)
  unfold inductionRank
  rcases hh with hh | ⟨he, hH, hG⟩
  · split_ifs <;> omega
  · rw [ite_eq_left hH, ite_eq_right hG, he]
    omega

theorem inductionStep_wf (F : Type u) [Field F] [NumberField F] :
    WellFounded (InductionStep (F := F)) :=
  Subrelation.wf (fun h => InductionStep.rank_lt h) (measure (inductionRank (F := F))).wf

/-- One instance of the §7 coefficient construction, with the quotient
used for its semisimple classes. -/
structure EllipticCase (F : Type u) [Field F] [NumberField F] where
  group : GlobalKGroup F
  quotient : GlobalKGroup F
  projection : GlobalCentralExtension group quotient
  character : projection.globalKernel.Character
  S : Finset (Place F)
  tests : GeometricTests character S
  basis : DistributionBasis character S tests
  coefficients : CoefficientFamilies.{u,v,w,r} basis

/-- Global Theorem 1 for the specified instances over the smaller groups.
The choice of family determines the central data and the eligible place sets. -/
def InductionHypothesis (G : GlobalKGroup F) (X : Set (EllipticCase.{u,v,w,r} F)) : Prop :=
  ∀ e ∈ X, InductionStep e.group G → e.coefficients.EllipticComparison

/-- Resolve the induction on any family for which the noncentral and
central comparisons have both been established under the smaller cases. -/
theorem ellipticComparison_of_steps (X : Set (EllipticCase.{u,v,w,r} F))
    (hn : ∀ e ∈ X, InductionHypothesis e.group X →
      NoncentralComparison e.projection e.coefficients)
    (hc : ∀ e ∈ X, InductionHypothesis e.group X →
      CentralComparison e.projection e.coefficients) :
    ∀ e ∈ X, e.coefficients.EllipticComparison := by
  have h (G : GlobalKGroup F) : ∀ e ∈ X, e.group = G → e.coefficients.EllipticComparison := by
    induction G using (inductionStep_wf F).induction with
    | h G ih =>
      intro e he hG
      subst G
      have hsmall : InductionHypothesis e.group X :=
        fun d hd hstep => ih d.group hstep d hd rfl
      exact ((hn e he hsmall).reduce _ _).mpr (hc e he hsmall)
  exact fun e he => h e.group e he rfl

end Langlands.Stabilization.Geometric.Descent

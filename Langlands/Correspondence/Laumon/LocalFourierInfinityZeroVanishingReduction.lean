import Langlands.Correspondence.Laumon.CanonicalExtensionLisse
import Langlands.Correspondence.Laumon.FourierFiniteOriginVanishing
import Langlands.Correspondence.Laumon.LocalFourierSlopeVanishing

/-!
# Reduction of infinity-to-zero vanishing to the finite chart

The finite-cycle rank formula and the stalk comparison at `(∞, 0')` imply the vanishing
in Laumon (2.5.4) for slopes at least one, in both directions.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry

attribute [-instance] CategoryTheory.sfbRegularAbMonoidal CategoryTheory.sfbRegularAbSymmetric
attribute [-instance] WeilConjectures.CompletedCoefficientPushforward.hasDerived
attribute [local instance 20000] HasDerivedCategory.ofIsGrothendieckAbelian

namespace Langlands.Henniart.Laumon

attribute [local instance] Langlands.LocalField.Laurent.valuativeRel

/-- The stalk consequence of Laumon (2.4.2.1)(ii) for the perverse representative `j_!F[1]`.
The degree `−1` global stalk at `(∞,0')` and the unshifted degree-one local stalk of the
punctured infinity restriction are isomorphic. -/
def LocalFourierInfinityZeroStalkComparisonStatement : Prop :=
  ∀ (k : Type u) [Field k] [Fintype k] (ℓ : ℕ) [Fact ℓ.Prime] [Fact (ringChar k ≠ ℓ)]
    (ψ : AddChar k (PadicAlgCl ℓ)) (F : ProEtale.LisseSheaf ℓ (gmOpen k))
    (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity)),
    Nonempty (F.upperStar ℓ (puncturedEndToGm k .infinity) ≅ V) →
    Nonempty (finiteFourierOriginChartStalk ℓ ψ (zeroExtendedShift k ℓ F) ≅
      localFourierInfinityZero ℓ ψ V)

/-- The reduction of Laumon's infinity-to-zero slope vanishing to the finite-cycle rank formula
and the degree-shifted comparison on the chart at `(∞,0')`. -/
def LocalFourierInfinityZeroVanishingReductionStatement : Prop :=
  FourierFiniteCycleRankStatement.{u} → LocalFourierInfinityZeroStalkComparisonStatement.{u} →
    LocalFourierInfinityZeroVanishingStatement.{u}

/-- The finite-origin stalk of the canonical extension vanishes by the slope bound, and the
local chart comparison transports this vanishing to the two local transforms. -/
theorem localFourierInfinityZeroVanishingReduction :
    LocalFourierInfinityZeroVanishingReductionStatement.{u} := by
  intro hRank hComparison k _ _ ℓ _ hℓ ψ hψ
  have hVanishing (V : ProEtale.LisseSheaf ℓ (puncturedEnd k .infinity))
      (hV : localFourierInputSlopes (e := .infinity) V ⊆ Set.Ici 1) :
      IsZero (localFourierInfinityZero ℓ ψ V) := by
    obtain ⟨F, ⟨a⟩, _⟩ := exists_lisse_upperStar_puncturedEndToGm k ℓ hℓ.out.symm .infinity V
    let b := (FiniteRepresentation.restrictFunctor (completionRestriction k)).mapIso
      ((fieldMonodromyFunctor ℓ (endField k) (endGenericClosure k)).mapIso a)
    have hDisjoint :
        Disjoint (slopeSupport (MonoidHom.id _) (infinityLisseMonodromy k ℓ F)) (Set.Ico 0 1) := by
      refine Set.disjoint_left.mpr fun μ hμ hμI ↦ ?_
      have hInput : μ ∈ localFourierInputSlopes (e := .infinity) V := fun hBot ↦
        hμ ((slopeSummand_eq_bot_iff_of_iso k ℓ b μ).mpr hBot)
      exact (not_lt_of_ge (hV hInput)) hμI.2
    obtain ⟨c⟩ := hComparison k ℓ ψ F V ⟨a⟩
    exact (isZero_finiteFourierOriginChartStalk_zeroExtendedShift ℓ hRank ψ hψ F hDisjoint).of_iso
      c.symm
  exact ⟨hVanishing, hVanishing⟩

end Langlands.Henniart.Laumon

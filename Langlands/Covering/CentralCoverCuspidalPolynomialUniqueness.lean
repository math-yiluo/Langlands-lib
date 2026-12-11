import Langlands.Covering.CentralCoverLeadingConstantTermInjectivity
import Langlands.Global.IntertwiningDifference.GoodCompact

noncomputable section

open AlgebraicGeometry CategoryTheory MeasureTheory Set Polynomial Multiplicative
open scoped Classical CategoryTheory.MonObj

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.GroupScheme.RealTorusSpace Langlands.Global AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.Aubert.General.RationalPointFamily

universe u v

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  {fam : StandardParabolicFamily F G} {E : Type v} [Group E] [TopologicalSpace E]
  [IsTopologicalGroup E] {π : E →* AdelicGroupPoints F G}
  {σ : AdelicGroupPoints.rationalSubgroup F G →* E} (j : CoverStandardRadicalLifts fam π σ)
  (hπ : IsFiniteCentralCovering π) (hσ : IsRationalLift π σ)
  (s : ∀ Q : StandardIndex F G fam.i fam.ν, CoverPositiveSplitSection fam π Q)
  {N : ℕ} (rho : MatrixRepresentation G (Fin N))

attribute [local instance] StandardParabolicFamily.closedU StandardParabolicFamily.affineU
  StandardParabolicFamily.isClosedImmersion_p

local notation "Idx" => StandardIndex F G fam.i fam.ν
local notation "D[" J "]" => RealCharacterDual F (fam.P J)
local notation "ML[" J "]" => fam.M J
local notation "qL[" J "]" => (fam.l J ≫ fam.p J)
local notation "iL[" J "]" => ContinuousMonoidHom.toMonoidHom (AdelicGroupPoints.map F ML[J] G qL[J])
local notation "EL[" J "]" => CoverPullback π iL[J]
local notation "πL[" J "]" => coverPullbackProjection π iL[J]
local notation "σL[" J "]" => coverPullbackRationalLift (π := π) qL[J] hσ
local notation "liftL[" J "]" => isRationalLift_coverPullback qL[J] hσ
local notation "νL[" J "]" => coverNormOneQuotientMeasure (coverPullback qL[J] hπ) liftL[J]
local notation "B₀" => (Subtype.mk ∅ (empty_subset (simpleRelativeRoots fam.i fam.ν)) : Idx)

variable {d : ℕ} (hG : SmoothOfRelativeDimension d G.X.hom)
  (hcalc : AdelicDifferentialCommutator F G hG)

/-- Finite translation factors all of whose exponents are nonleading give a
homogeneous cuspidal system with zero automorphic kernel. -/
def CoverCuspidalPolynomialUniquenessStatement : Prop :=
  have := ‹IsTopologicalGroup E›
  0 < N → IsClosedSubgroup rho → ∀ {K : Subgroup (AdelicGroupPoints F G)},
    IsMaximalCompactSubgroup F G K → IsIwasawaCompact (fam.p B₀) K → ∀ f : E → ℂ,
    IsCoverAutomorphicFunctionOn hG hcalc π σ.range (K.comap (ofInfinite F G).toMonoidHom) rho f →
    ∀ (size : Idx → ℕ) (label : ∀ J : Idx, Fin (size J) → ComplexCharacterParameter F (fam.P J))
      (m : ∀ J, Fin (size J) → ℕ),
      (∀ J i, ¬ fam.IsLeadingExponent J (label J i)) →
      (∀ (J : Idx) (H : Subgroup (InfiniteAdelicGroupPoints F ML[J])), CompactIwasawa.IsMaximalCompact H →
        ∀ ψ : EL[J] → ℂ, IsCoverAutomorphicFunctionOn (fam.leviSmooth J)
          (adelicDifferentialCommutator_of_smooth F ML[J] (fam.leviSmooth J)) πL[J] (σL[J]).range H
          (rho.restrict qL[J]) ψ → IsCoverCuspidal πL[J] σL[J] ψ →
        (∀ y : E, Integrable (coverLeviTestIntegrand fam J hσ ψ y (j.constantTerm J f)) νL[J]) ∧
          ∀ a : D[J], aeval (leftTranslationEnd ((s J).lift (ofAdd a)))
            (∏ i : Fin (size J), (X - C (Complex.exp (complexParameterPairing F (fam.P J) (label J i) a))) ^
              (m J i + 1)) (coverLeviTestPairing fam J hπ hσ ψ (j.constantTerm J f)) = 0) → f = 0

set_option maxHeartbeats 1300000 in
theorem coverCuspidalPolynomialUniqueness :
    CoverCuspidalPolynomialUniquenessStatement j hπ hσ s rho hG hcalc := by
  intro hN hrho K hKmax hKmin f hf size label m hNonleading hEq
  have hKi : CompactIwasawa.IsMaximalCompact (K.comap (ofInfinite F G).toMonoidHom) := by
    rw [hKmax.comap_ofInfinite_eq_map_infinite]
    exact hKmax.isMaximalCompact_map_infinite
  apply j.coverLeadingConstantTermInjectivity hπ hσ hG hcalc rho s f hN hKmin _ hKi hf
  intro J hlow
  have hKJ := hKmin.of_range_le ((fam.le_iff_range_le B₀ J).mp (empty_subset _))
  obtain ⟨S, parts, hsum, hParts⟩ := coverCuspidalConstantTermSupport fam J hπ hσ j hKJ rho hN hG hcalc
    (s J).lift Finset.univ (label J) (m J) hKmax hrho (s J).continuous_lift
    (s J).lift_mem f hf hlow (hEq J)
  refine ⟨S, parts, hsum, fun z hz => ⟨(hParts z hz).1, fun hne => ?_⟩⟩
  obtain ⟨i, _, rfl⟩ := (hParts z hz).2 hne
  exact hNonleading J i

end Langlands.Covering.CentralCover

import Langlands.Global.AdelicSiegelCoveringTruncationData
import Langlands.Global.AdelicCompactTruncationBaseCases
import Langlands.Global.AdelicIntrinsicStandardFamily

/-! # The per-compact truncation estimate with Siegel coverings, and the induction on the rank

The per-compact statement `CompactTruncationEstimateStatement` assumes that the characteristic
regions of the chosen data cover the norm-one quotient. This module states the same comparison
under Arthur's stronger covering hypothesis for the Siegel sets of every standard parabolic
(`IsSiegelCovering`), shows that this version implies
`EisensteinTemperedTruncationEstimateStatement`, and that it follows by strong induction on the
number of simple relative roots from its inductive step: in positive rank, the estimate for the
proper standard sources, assuming the Siegel version for the intrinsic standard families of all
proper standard Levi subgroups. Relative rank zero and the full source are the base cases of
`AdelicCompactTruncationBaseCases`.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation

namespace StandardParabolicFamily

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G)

/-- Siegel data covering every standard parabolic give characteristic regions covering the
norm-one quotient. -/
theorem truncationRegion_covering_of_siegelCovering {K : Subgroup (AdelicGroupPoints F G)}
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    {C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)} {T₀ : V fam.T} (hC : C.compactSubgroup = K)
    (hsiegel : IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀) :
    ∀ q : NormOneRationalQuotient F G, ∃ T, q ∈ fam.truncationRegion hK C T₀ T :=
  characteristicRegion_covering_of_siegelCovering fam.connectedReductive fam.maximalSplit
    fam.coroots (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot
    fam.generic hC hsiegel

/-- The per-compact truncation estimate with Siegel coverings, for one standard family: the
conclusion of `CompactTruncationEstimateStatement` for `fam`, with the covering of the norm-one
quotient by characteristic regions replaced by the covering of `G(𝔸)` by the Siegel sets of
every standard parabolic. -/
def SiegelCompactTruncationEstimateFor : Prop :=
  ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (T₀ : V fam.T) (vol : StandardIndex F G fam.i fam.ν → ℝ),
    IsMaximalCompactSubgroup F G K →
    (∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
    C.compactSubgroup = K → IsRationalCovering C →
    IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ →
    fam.IsTruncationHaarWeight hK vol →
    fam.TruncationEstimateAtStatement hK C T₀ vol

local instance siegelInductionLeviAffineHom (Q : StandardIndex F G fam.i fam.ν) :
    IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
local instance siegelInductionLeviAffine (Q : StandardIndex F G fam.i fam.ν) :
    IsAffine (fam.M Q).X.left :=
  fam.affineM Q
local instance siegelInductionLeviFiniteType (Q : StandardIndex F G fam.i fam.ν) :
    LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

/-- The lower-rank hypothesis: the per-compact estimate with Siegel coverings for the intrinsic
standard family of every proper standard Levi subgroup. -/
def LowerSiegelCompactTruncationEstimates : Prop :=
  ∀ Q : StandardIndex F G fam.i fam.ν, Q < fam.top →
    (fam.intrinsicStandardFamily Q).SiegelCompactTruncationEstimateFor

end StandardParabolicFamily

open StandardParabolicFamily

/-- **Per-compact form of the truncation estimate with Siegel coverings.** A derived
strengthening of `EisensteinTemperedTruncationEstimateStatement` (Delorme 2023, Theorem 7.1):
for every standard family, every maximal compact `K` with minimal Iwasawa coverage, maximal
inverse images in all standard Levis and the positive-torus compatibility, all Siegel factors
`C` with compact subgroup `K` satisfying the rational covering (7.1), every base point `T₀`
such that `G(𝔸) = P₁(F) S^{P₁}(T₀, ω)` for every standard parabolic `P₁`, and the coroot Haar
weights `vol`, the characteristic-to-regularized comparison holds. Delorme fixes a maximal
compact subgroup in good position with respect to the minimal Levi subgroup; the predicates
admit further compacts. -/
def SiegelCompactTruncationEstimateStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G), fam.SiegelCompactTruncationEstimateFor

/-- The per-compact estimate with Siegel coverings gives the estimate for a chosen compact: the
reference compact, compact factors with both the Siegel covering for every standard parabolic
and the rational coverings, and the coroot Haar weights satisfy all the premises. -/
theorem eisensteinTemperedTruncationEstimate_of_siegelCompact
    (h : SiegelCompactTruncationEstimateStatement) :
    EisensteinTemperedTruncationEstimateStatement := by
  intro F _ _ G _ _ _ fam
  obtain ⟨K, hL, hLevi, hpos⟩ := fam.referenceIwasawaCompact
  let hK : IsIwasawaCompact (fam.p fam.bot) K := hL.isIwasawaCompact
  obtain ⟨C, T₀, hC, hcov, hsiegel⟩ := exists_siegelCovering_rationalCovering
    fam.connectedReductive fam.maximalSplit (fam.isIwasawaCompact_standardBot hK)
    fam.bijective_restrictToTorus_bot fam.generic
  have hcover := fam.truncationRegion_covering_of_siegelCovering hK hC hsiegel
  obtain ⟨vol, hvol⟩ := fam.exists_isTruncationHaarWeight hK
  exact ⟨K, hK, C, T₀, vol, hL.1, hLevi, hpos, hC, hcov, hcover, fun Q => (hvol Q).1,
    h F G fam K hK C T₀ vol hL.1 hLevi hpos hC hcov hsiegel hvol⟩

/-- **The inductive step of the per-compact truncation estimate with Siegel coverings.** In
positive relative rank, if the Siegel version of the per-compact estimate holds for the
intrinsic standard families of all proper standard Levi subgroups, then for every compact
satisfying the predicates of `SiegelCompactTruncationEstimateStatement`, all compact factors,
base points with the Siegel covering for every standard parabolic, and coroot Haar weights,
the comparison holds for every proper standard source `P ≠ G`. -/
def SiegelCompactTruncationInductionStepStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (fam : StandardParabolicFamily F G),
    (simpleRelativeRoots fam.i fam.ν).Nonempty →
    fam.LowerSiegelCompactTruncationEstimates →
  ∀ (K : Subgroup (AdelicGroupPoints F G)) (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅))
    (T₀ : V fam.T) (vol : StandardIndex F G fam.i fam.ν → ℝ),
    IsMaximalCompactSubgroup F G K →
    (∀ J, IsMaximalCompactSubgroup F (fam.M J)
      (K.comap (map F (fam.M J) G (fam.l J ≫ fam.p J)).toMonoidHom)) →
    IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
    C.compactSubgroup = K → IsRationalCovering C →
    IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ →
    fam.IsTruncationHaarWeight hK vol →
    ∀ P : StandardIndex F G fam.i fam.ν, P ≠ fam.top →
      fam.TruncationEstimateAtSourceStatement hK C T₀ vol P

/-- The inductive step and the base cases give the per-compact estimate with Siegel coverings,
by strong induction on the number of simple relative roots. -/
theorem siegelCompactTruncationEstimate_of_inductionStep
    (h : SiegelCompactTruncationInductionStepStatement) :
    SiegelCompactTruncationEstimateStatement := by
  suffices H : ∀ (n : ℕ) (F : Type) [Field F] [NumberField F]
      (G : GroupScheme (Spec (CommRingCat.of F)))
      [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
      (fam : StandardParabolicFamily F G),
      Set.ncard (simpleRelativeRoots fam.i fam.ν) = n → fam.SiegelCompactTruncationEstimateFor by
    intro F _ _ G _ _ _ fam
    exact H _ F G fam rfl
  intro n
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    intro F _ _ G _ _ _ fam hn K hK C T₀ vol hMax hLevi hpos hC hcov hsiegel hvol
    by_cases hΔ : simpleRelativeRoots fam.i fam.ν = ∅
    · exact fam.truncationEstimateAt_of_rankZero hK C T₀ hΔ hMax hC hcov
        (fam.truncationRegion_covering_of_siegelCovering hK hC hsiegel) hvol
    · have hroot : (simpleRelativeRoots fam.i fam.ν).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr hΔ
      refine (fam.truncationEstimateAt_iff_forall_source hK C T₀ vol).mpr fun P => ?_
      by_cases hP : P = fam.top
      · subst hP
        exact fam.truncationEstimateAtSource_top_of_haarWeight hK C T₀ hroot hMax hC hcov
          (fam.truncationRegion_covering_of_siegelCovering hK hC hsiegel) hvol
      · refine h F G fam hroot (fun Q hQ => ?_) K hK C T₀ vol hMax hLevi hpos hC hcov hsiegel
          hvol P hP
        have hlt := (fam.intrinsicStandardCompact Q (K := K) hK hLevi hpos).2.2.2 hQ
        exact ih _ (hn ▸ hlt) F (fam.M Q) (fam.intrinsicStandardFamily Q) rfl

/-- `EisensteinTemperedTruncationEstimateStatement` follows from the inductive step of the
per-compact estimate with Siegel coverings. -/
theorem eisensteinTemperedTruncationEstimate_of_siegelInductionStep
    (h : SiegelCompactTruncationInductionStepStatement) :
    EisensteinTemperedTruncationEstimateStatement :=
  eisensteinTemperedTruncationEstimate_of_siegelCompact
    (siegelCompactTruncationEstimate_of_inductionStep h)

end Langlands.Global

import Langlands.Global.AdelicSiegelCompactTruncationInduction
import Langlands.Global.AdelicIntrinsicSiegelCovering
import Langlands.Global.AdelicIntrinsicLeviTruncationSector
import Langlands.Global.AdelicLowerComparisonWitnesses

/-! # The lower-rank truncation estimate at a standard Levi

The inductive step of the per-compact truncation estimate with Siegel coverings assumes the
Siegel version of the estimate for the intrinsic standard family of every proper standard Levi
`M_Q`. This module instantiates that hypothesis at one standard Levi with the data inherited
from the ambient group: the inverse image `K_M` of the ambient compact, compact factors of the
intrinsic family with compact subgroup `K_M` satisfying the rational covering, every lower
cutoff whose values on the simple roots of `M_Q` are at most those of the ambient base point
(in particular the projection of the ambient base point to the coroot span of `M_Q`), and every
coroot Haar weight of the intrinsic family.
-/

noncomputable section

open CategoryTheory AlgebraicGeometry MeasureTheory Set
open scoped CategoryTheory.MonObj

set_option autoImplicit false

namespace Langlands.Global.StandardParabolicFamily

open GroupScheme GroupScheme.RealTorusSpace AdelicGroupPoints AdelicSiegelFactors ArthurTruncation
  Automorphic.GroupSchemeFunctions Langlands.Analysis.Meromorphic

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
  (fam : StandardParabolicFamily F G) (Q : StandardIndex F G fam.i fam.ν)
  {K : Subgroup (AdelicGroupPoints F G)}

local notation "M" => fam.M Q
local notation "low" => fam.intrinsicStandardFamily Q
set_option quotPrecheck false in
local notation "KM" => K.comap (map F (fam.M Q) G (fam.l Q ≫ fam.p Q)).toMonoidHom
local notation "cutoff" => fam.intrinsicLeviTruncationParameter Q

private local instance lowerInductionLeviAffineHom : IsAffineHom (fam.M Q).X.hom :=
  (fam.isCompatible Q).levi.isConnectedReductive.isAffineHom
private local instance lowerInductionLeviAffine : IsAffine (fam.M Q).X.left :=
  fam.affineM Q
private local instance lowerInductionLeviFiniteType : LocallyOfFiniteType (fam.M Q).X.hom :=
  fam.finiteTypeM Q

/-- **The lower-rank estimate at a standard Levi.** Let `K` be a compact subgroup of `G(𝔸)`
with minimal Iwasawa coverage, maximal inverse images in all standard Levis and the
positive-torus compatibility, `C` compact factors with compact subgroup `K` satisfying the
rational covering, and `T₀` a base point with the Siegel covering for every standard parabolic.
If the per-compact estimate with Siegel coverings holds for the intrinsic standard family of
`M_Q`, then for every proof that the inverse image `K_M` of `K` in `M_Q(𝔸)` has Iwasawa coverage
for the minimal parabolic of the intrinsic family, there are compact factors `C_M` of the
intrinsic family with compact subgroup `K_M` satisfying the rational covering such that the
conclusion of `TruncationEstimateAtStatement` holds for the intrinsic family with `K_M`, `C_M`,
every lower cutoff `T₁` with `α(T₁) ≤ α(T₀)` for the simple roots `α` of `M_Q`, and every coroot
Haar weight of the intrinsic family. -/
def LowerInductionEstimateStatement : Prop :=
  ∀ (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T),
    (∀ I : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M I)
      (K.comap (map F (fam.M I) G (fam.l I ≫ fam.p I)).toMonoidHom)) →
    IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K →
    C.compactSubgroup = K → IsRationalCovering C →
    IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀ →
    (low).SiegelCompactTruncationEstimateFor →
    ∀ hKL : IsIwasawaCompact ((low).p (low).bot) KM,
    ∃ CL : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
        (Standard.leviScheme (low).i (low).ν ∅),
      CL.compactSubgroup = KM ∧ IsRationalCovering CL ∧
      ∀ T₁ : V fam.T, (∀ α ∈ Q.val, eval fam.T α T₁ ≤ eval fam.T α T₀) →
      ∀ volM : StandardIndex F M (low).i (low).ν → ℝ, (low).IsTruncationHaarWeight hKL volM →
        (low).TruncationEstimateAtStatement hKL CL T₁ volM

/-- The compact factors are those of `intrinsicSiegelCovering`; the remaining premises of the
lower estimate are `intrinsicStandardCompact` and the maximality of `K_M`. -/
theorem lowerInductionEstimate : fam.LowerInductionEstimateStatement Q (K := K) := by
  intro hK C T₀ hLevi hpos hC hrat hsiegel hlow hKL
  obtain ⟨-, hposL, hLeviL, -⟩ := fam.intrinsicStandardCompact Q (K := K) hK hLevi hpos
  obtain ⟨CL, hCL, hratL, hsiegelL⟩ :=
    fam.intrinsicSiegelCovering Q (K := K) hK C T₀ hC hrat hsiegel (hLevi Q) hKL
  refine ⟨CL, hCL, hratL, fun T₁ hT₁ volM hvolM => ?_⟩
  exact hlow KM hKL CL T₁ volM (hLevi Q) hLeviL hposL hCL hratL (hsiegelL T₁ hT₁) hvolM

/-- The lower estimate at the projection of the ambient base point: the cutoff
`intrinsicLeviTruncationParameter Q T₀` has the same values as `T₀` on the simple roots of
`M_Q`. For a proper `Q` the hypothesis on the intrinsic family is part of
`LowerSiegelCompactTruncationEstimates`. -/
theorem lowerInductionEstimate_cutoff (hQ : Q < fam.top)
    (hK : IsIwasawaCompact (fam.p fam.bot) K)
    (C : CompactFactors F G (Standard.unipotentScheme fam.i fam.ν ∅)
      (Standard.leviScheme fam.i fam.ν ∅)) (T₀ : V fam.T)
    (hLevi : ∀ I : StandardIndex F G fam.i fam.ν, IsMaximalCompactSubgroup F (fam.M I)
      (K.comap (map F (fam.M I) G (fam.l I ≫ fam.p I)).toMonoidHom))
    (hpos : IsPositiveTorusCompatible F G fam.T fam.i fam.ν fam.T (𝟙 fam.T) K)
    (hC : C.compactSubgroup = K) (hrat : IsRationalCovering C)
    (hsiegel : IsSiegelCovering fam.connectedReductive fam.maximalSplit
      (fam.isIwasawaCompact_standardBot hK) fam.bijective_restrictToTorus_bot C T₀)
    (hlow : fam.LowerSiegelCompactTruncationEstimates)
    (hKL : IsIwasawaCompact ((low).p (low).bot) KM) :
    ∃ CL : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
        (Standard.leviScheme (low).i (low).ν ∅),
      CL.compactSubgroup = KM ∧ IsRationalCovering CL ∧
      ∀ volM : StandardIndex F M (low).i (low).ν → ℝ, (low).IsTruncationHaarWeight hKL volM →
        (low).TruncationEstimateAtStatement hKL CL (cutoff T₀) volM := by
  obtain ⟨CL, hCL, hratL, H⟩ :=
    fam.lowerInductionEstimate Q (K := K) hK C T₀ hLevi hpos hC hrat hsiegel (hlow Q hQ) hKL
  exact ⟨CL, hCL, hratL, H (cutoff T₀) fun α hα =>
    (fam.intrinsicLeviTruncationParameter_eval Q T₀ hα).le⟩

set_option quotPrecheck false in
local notation "IdxL" => StandardIndex F (fam.M Q) (low).i (low).ν
set_option quotPrecheck false in
local notation "ParamL[" L "]" => ComplexCharacterParameter F ((low).P L)
set_option quotPrecheck false in
local notation "ZL" => (low).positiveSplitComponent (low).top
local notation "dM" => normOneRationalQuotientHaarMeasure F (fam.M Q)

/-- **Lower comparisons for finitely many pairs.** Assume the conclusion of
`TruncationEstimateAtStatement` for the intrinsic standard family of `M_Q`, with the compact
`K_M`, compact factors `C_M`, a lower cutoff `T₁` and weights `vol_M`. Fix a closed matrix
embedding of `M_Q` and finite index types `Iu`, `Iv`. For `j ∈ Iu` let `P j` be a standard
source of the intrinsic family with the closed immersion, Iwasawa coverage by `K_M`, a root
presentation `r j` with its injectivity and finiteness data and split tori, `φ j` a
square-integrable inducing form for `P j`, and `E j` a function of the parameter of `P j`,
meromorphic in coordinates on a domain containing the imaginary parameters and equal to the
Eisenstein series of `φ j` on a region of regular parameters; let `e j`, `ec j` be real and
complex coordinates matching the imaginary chart, `eT` coordinates on the cutoff space and `eZ`
coordinates on the real character dual of the top parabolic of the intrinsic family (the lower
estimate takes one; the conclusion, at the central point `1`, does not involve it). For `l ∈ Iv` let `Φ l` be a logarithmically
square-integrable automorphic form on `M_Q(𝔸)`. Then there are thresholds `R p`, weak pairing
expansions `expansion p y z` and open dense sets `generic p` of real parameters, for the pairs
`p = (j, l)`, such that on `generic p` the expansions describe the weak constant terms of
`E j` at the imaginary parameter `i y` and of `Φ l` (`IsWeakConstantTermPairingExpansion`) and
pass the nonvanishing test `IsRegular`; and for all continuous linear maps `yL j` from common
parameters `x`, every threshold `R₀ ≥ R p`, every bounded set `B₀` of parameters with
`yL j x ∈ generic (j, l)` and every sector opening `δ > 0` there are `B ≥ 0` and `ε > 0` such
that, for all `x ∈ B₀`, all pairs and all sector cutoffs `τ` regular above `R₀`, the truncated
pairing of `E j (i yL j x)` and `Φ l` at the central point `1` is defined and differs from the
regularized pairing of `expansion p (yL j x) 1` by at most `B e^{-ε ‖τ‖}`. -/
def LowerInductionComparisonsStatement : Prop :=
  ∀ (hKL : IsIwasawaCompact ((low).p (low).bot) KM)
    (CL : CompactFactors F M (Standard.unipotentScheme (low).i (low).ν ∅)
      (Standard.leviScheme (low).i (low).ν ∅)) (T₁ : V fam.T) (volM : IdxL → ℝ),
    (low).TruncationEstimateAtStatement hKL CL T₁ volM →
  ∀ {N d : ℕ} (rho : MatrixRepresentation M (Fin N))
    (hsmooth : SmoothOfRelativeDimension d (fam.M Q).X.hom)
    (hcalc : AdelicDifferentialCommutator F M hsmooth), IsClosedSubgroup rho →
  ∀ {Iu Iv : Type} [Fintype Iu] [Fintype Iv] (P : Iu → IdxL)
    (φ : Iu → AdelicGroupPoints F M → ℂ) (Φ : Iv → AdelicGroupPoints F M → ℂ),
    (∀ l, IsLogSquareIntegrableAutomorphicForm F M KM rho hsmooth hcalc (Φ l)) →
    (∀ j, IsSquareIntegrableInducedForm KM hKL.isCompact rho hsmooth hcalc
      ((low).p (P j)) ((low).iU (P j)) ((low).l (P j)) (φ j)) →
  ∀ (_ : ∀ j, IsClosedImmersion ((low).p (P j)).hom.hom.left)
    (hKP : ∀ j, IsIwasawaCompact ((low).p (P j)) KM)
    (r : ∀ j, ParabolicRootPresentation ((low).p (P j)) ((low).l (P j)) ((low).a (P j)))
    (_ : ∀ j, Mono (r j).data.i.hom.hom.left) (_ : ∀ j, Fintype (relativeWeylGroup (r j).data.i))
    (_ : ∀ j, Mono (CommGroupScheme.groupHom (r j).data.f).hom.hom.left)
    (hA : ∀ j, IsSplitTorus ((low).A (P j)).toGrp) (hT : ∀ j, IsSplitTorus (r j).data.T.toGrp)
    (E : ∀ j, ParamL[P j] → AdelicGroupPoints F M → ℂ) (DE : ∀ j, Set ParamL[P j]),
    (∀ j, Set.range (imaginaryParameter F ((low).P (P j))) ⊆ DE j) →
    (∀ j g, IsMeromorphicInCoordinatesOn (fun lam => E j lam g) (DE j)) →
    (∀ j, ∃ R : ℝ, ∀ lam, (r j).IsRegularParameter (hA j) (hT j) R lam →
      E j lam = (hKP j).eisensteinSeries (φ j) lam) →
  ∀ {nL : Iu → ℕ} {n m nZ : ℕ}
    (e : ∀ j, (Fin (nL j) → ℝ) ≃ₗ[ℝ] RealCharacterParameter F ((low).P (P j)))
    (ec : ∀ j, (Fin (nL j) → ℂ) ≃ₗ[ℂ] ParamL[P j]) (eT : V fam.T ≃ₗ[ℝ] (Fin m → ℝ))
    (_ : RealCharacterDual F ((low).P (low).top) ≃ₗ[ℝ] (Fin nZ → ℝ)),
    (∀ j (y : Fin (nL j) → ℝ), ec j (fun i => (y i : ℂ) * Complex.I) =
      imaginaryParameter F ((low).P (P j)) (e j y)) →
    ∃ (R : Iu × Iv → ℝ)
      (expansion : ∀ p : Iu × Iv, (Fin (nL p.1) → ℝ) → ZL → ∀ L : IdxL,
        (low).UnitaryPairingExpansion L)
      (generic : ∀ p : Iu × Iv, Set (Fin (nL p.1) → ℝ)),
      (∀ p, IsOpen (generic p) ∧ Dense (generic p)) ∧
      (∀ p, ∀ y ∈ generic p, ∀ z : ZL,
        (low).IsWeakConstantTermPairingExpansion hsmooth hcalc rho hKL z
          (E p.1 (ec p.1 (fun i => (y i : ℂ) * Complex.I))) (Φ p.2) (expansion p y z) ∧
        ∀ L, (expansion p y z L).IsRegular) ∧
      ∀ (yL : ∀ j, (Fin n → ℝ) →L[ℝ] (Fin (nL j) → ℝ)) (R₀ : ℝ) (B₀ : Set (Fin n → ℝ)),
        Bornology.IsBounded B₀ → (∀ p, R p ≤ R₀) →
        (∀ x ∈ B₀, ∀ p : Iu × Iv, yL p.1 x ∈ generic p) →
        ∀ δ : ℝ, 0 < δ → ∃ B ε : ℝ, 0 ≤ B ∧ 0 < ε ∧
          ∀ x ∈ B₀, ∀ p : Iu × Iv, ∀ τ ∈ (low).truncationSector eT δ,
            (low).IsRegularTruncationParameter R₀ (eT.symm τ) →
            IntegrableOn ((low).truncatedPairingIntegrand 1
                (E p.1 (ec p.1 (fun i => (yL p.1 x i : ℂ) * Complex.I))) (Φ p.2))
              ((low).truncationRegion hKL CL T₁ (eT.symm τ)) dM ∧
            ‖(low).truncatedPairing hKL CL T₁ (eT.symm τ) 1
                (E p.1 (ec p.1 (fun i => (yL p.1 x i : ℂ) * Complex.I))) (Φ p.2) -
              (low).regularizedPairing volM (expansion p (yL p.1 x) 1) (eT.symm τ)‖ ≤
              B * Real.exp (-(ε * ‖τ‖))

/-- Apply the lower estimate to every pair, choose its witnesses, take the generic sets of
their labels (`isRegular_of_mem_genericParameterRegion` gives the regularity) and combine the
witnesses with `uniformComparisons_of_estimateWitnesses`. -/
theorem lowerInductionComparisons : fam.LowerInductionComparisonsStatement Q (K := K) := by
  intro hKL CL T₁ volM hest N d rho hsmooth hcalc hrho Iu Iv _ _ P φ Φ hΦ hφ hcl hKP r hm₁ hfin
    hm₂ hA hT E DE hDE hmer hreg nL n m nZ e ec eT eZ hec
  have hsrc := ((low).truncationEstimateAt_iff_forall_source hKL CL T₁ volM).mp hest
  have H : ∀ p : Iu × Iv, _ := fun p =>
    hsrc (P p.1) rho hsmooth hcalc hrho (Φ p.2) (φ p.1) (hΦ p.2) (hφ p.1) (hcl p.1) (hKP p.1)
      (r p.1) (hm₁ p.1) (hfin p.1) (hm₂ p.1) (hA p.1) (hT p.1) (E p.1) (DE p.1) (hDE p.1)
      (hmer p.1) (hreg p.1) (e p.1) (ec p.1) eT eZ (hec p.1)
  choose R Lab expansion ω Dω hspec using H
  let generic (p : Iu × Iv) : Set (Fin (nL p.1) → ℝ) :=
    {y | ec p.1 (fun i => (y i : ℂ) * Complex.I) ∈ (low).genericParameterRegion (P p.1) (Lab p)}
  refine ⟨R, expansion, generic, fun p => ⟨(hspec p).2.1, (hspec p).2.2.1⟩,
    fun p y hy z => ⟨((hspec p).2.2.2.1 y hy z).1, fun L =>
      UnitaryPairingExpansion.isRegular_of_mem_genericParameterRegion hy _
        (((hspec p).2.2.2.1 y hy z).2 L)⟩, ?_⟩
  intro yL R₀ B₀ hB₀ hR hgen δ hδ
  exact (low).uniformComparisons_of_estimateWitnesses hKL CL volM eT eZ T₁ R₀
    (Ix := Iu × Iv) (fun p => nL p.1) (fun p => yL p.1)
    (fun p y => E p.1 (ec p.1 (fun i => (y i : ℂ) * Complex.I))) (fun p => Φ p.2) R expansion ω
    generic B₀ hB₀ hR hgen (fun p T hT y hy => ((hspec p).2.2.2.2.1 T hT 1).2.2.2 y hy)
    (fun p => (hspec p).2.2.2.2.2) δ hδ

end Langlands.Global.StandardParabolicFamily

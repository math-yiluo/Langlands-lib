import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalDegreeZeroOperatorCentralFinite
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSourceSynthesisReduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalSpecialPacketCompact
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCompactHeightAdaptationProof
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalCuspidalCompactComparison
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalTemperedInduction
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.CompactHeightEnvelope

/-! # Proposition VIII.4.1 from degree-zero operators at special-vertex compacts

The actual central level span and the raw central-integral level image of
`RationalCuspidalCentralProjectionFiniteStatement` are built from the Schwartz
space and its cuspidal subspace. These depend on the Iwasawa compact `K` and
on the closed matrix height `ρ` only through the Schwartz space as a subspace
of functions on `G(F)`, and that subspace is the same for all such choices.
Hence both conclusions of Proposition VIII.4.1 at one choice of `(K, ρ)` give
them at every other choice.

The module uses this to derive `RationalCuspidalCentralProjectionFiniteStatement`
from `RationalSourceDegreeZeroOperatorExistenceStatement`, which supplies an
operator with the degree-zero laws only at special-vertex compacts and at
heights integral on the compact.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.GroupScheme Langlands.AlgebraicGeometry.PointTopology Langlands.Plancherel
open Langlands.Aubert.General Langlands.BruhatTits.SpecialCompact

namespace Langlands.HarishChandraSchwartz

attribute [local instance] rationalWeightsIsAffine rationalWeightsTopology
  rationalWeightsTopologicalGroup rationalWeightsT2Field rationalWeightsLocallyCompact
  rationalWeightsMeasurableSpace rationalWeightsBorelSpace

section Rational

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F]
  {S T : CommGroupScheme (Spec (CommRingCat.of F))}
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom]
  [LocallyOfFiniteType G.X.hom]
  {i : S.toGrp ⟶ G} {ν : cocharacterLattice S} {s : T.toGrp ⟶ G}
  {K K' : OpenSubgroup (rationalPoints G)}
  (hKc : IsCompact (K : Set (rationalPoints G)))
  (hPK : IsIwasawaPair (standardParabolicPoints i ν ∅) K.toSubgroup)
  (hK'c : IsCompact (K' : Set (rationalPoints G)))
  (hPK' : IsIwasawaPair (standardParabolicPoints i ν ∅) K'.toSubgroup)
  {N M : ℕ} [Nonempty (Fin N)] [Nonempty (Fin M)]
  (ρ : MatrixRepresentation G (Fin N)) (τ : MatrixRepresentation G (Fin M))

/-- At a fixed compact, the actual Schwartz space is the same subspace of functions for any
two closed matrix heights: each height is bounded by an affine function of the other. -/
theorem rationalSchwartzSubmodule_eq_of_closedHeights
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ) :
    schwartzSubmodule (rationalXi hKc hPK) (rationalHeight (F := F) ρ) =
      schwartzSubmodule (rationalXi hKc hPK) (rationalHeight (F := F) τ) := by
  have hnu : ∀ {N₁ N₂ : ℕ} [Nonempty (Fin N₁)] [Nonempty (Fin N₂)]
      (ρ₁ : MatrixRepresentation G (Fin N₁)) (ρ₂ : MatrixRepresentation G (Fin N₂)),
      IsClosedSubgroup ρ₁ → ∀ f : rationalPoints G → ℂ,
      (∀ r : ℝ, nu (rationalXi hKc hPK) (rationalHeight (F := F) ρ₁) r f < ⊤) →
        ∀ r : ℝ, nu (rationalXi hKc hPK) (rationalHeight (F := F) ρ₂) r f < ⊤ := by
    intro N₁ N₂ _ _ ρ₁ ρ₂ hρ₁ f hf
    obtain ⟨c, hc⟩ := exists_one_add_rationalHeight_le ρ₁ hρ₁ ρ₂
    exact all_nu_lt_top_of_one_add_height_le_mul (rationalXi_pos K.isOpen hKc hPK)
      (rationalHeight_nonneg ρ₁) (rationalHeight_nonneg ρ₂) (le_max_right c 0)
      (fun x => (hc x).trans (mul_le_mul_of_nonneg_right (le_max_left c 0)
        (by linarith [rationalHeight_nonneg (F := F) ρ₁ x]))) hf
  unfold schwartzSubmodule
  congr 1
  funext L
  ext f
  rw [mem_levelSubmodule_iff, mem_levelSubmodule_iff]
  exact and_congr_right' ⟨hnu ρ τ hρ f, hnu τ ρ hτ f⟩

set_option maxRecDepth 4096 in
/-- If two choices of Iwasawa compact and matrix height give the same Schwartz space as a
subspace of functions, then they give the same raw central-integral level image: cuspidality,
`H`-bi-invariance and the central integral see only the underlying function. -/
theorem rationalCuspidalCentralLevelImage_eq_of_schwartzSubmodule_eq
    (h : schwartzSubmodule (rationalXi hKc hPK) (rationalHeight (F := F) ρ) =
      schwartzSubmodule (rationalXi hK'c hPK') (rationalHeight (F := F) τ))
    (muA : Measure (rationalPoints.map s).range) (χ : (rationalPoints.map s).range →* ℂˣ)
    (H : Subgroup (rationalPoints G)) :
    rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H =
      rationalCuspidalCentralLevelImage hK'c hPK' τ muA χ H := by
  have hmem : ∀ (f : RationalSchwartzSpace hKc hPK ρ) (g : RationalSchwartzSpace hK'c hPK' τ),
      (f : rationalPoints G → ℂ) = g →
        (f ∈ rationalCuspidalLevel hKc hPK ρ H ↔ g ∈ rationalCuspidalLevel hK'c hPK' τ H) := by
    intro f g hfg
    rw [mem_rationalCuspidalLevel, mem_rationalCuspidalLevel, mem_rationalCuspidalSubmodule,
      mem_rationalCuspidalSubmodule, hfg]
  let e := Space.equivOfSubmoduleEq h
  ext f
  constructor
  · rintro ⟨g, hg, hproj⟩
    have he := Space.coe_equivOfSubmoduleEq h g
    exact ⟨e g, (hmem g (e g) he.symm).mp hg, by rw [he, hproj]⟩
  · rintro ⟨g, hg, hproj⟩
    have he := Space.coe_equivOfSubmoduleEq_symm h g
    exact ⟨e.symm g, (hmem (e.symm g) g he).mpr hg, by rw [he, hproj]⟩

/-- The raw central-integral level image does not depend on the Iwasawa compact or on the
closed matrix height. -/
theorem rationalCuspidalCentralLevelImage_eq_of_closedHeights
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (muA : Measure (rationalPoints.map s).range) (χ : (rationalPoints.map s).range →* ℂˣ)
    (H : Subgroup (rationalPoints G)) :
    rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H =
      rationalCuspidalCentralLevelImage hK'c hPK' τ muA χ H :=
  rationalCuspidalCentralLevelImage_eq_of_schwartzSubmodule_eq hKc hPK hK'c hPK' ρ τ
    ((rationalSchwartzSubmodule_eq_of_closedHeights hKc hPK ρ τ hρ hτ).trans
      (rationalSchwartzSubmodule_eq K.isOpen hKc hPK K'.isOpen hK'c hPK' τ)) muA χ H

/-- The actual central level span does not depend on the Iwasawa compact or on the closed
matrix height. -/
theorem rationalCuspidalCentralLevelSpan_eq_of_closedHeights
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ)
    (muA : Measure (rationalPoints.map s).range) (χ : (rationalPoints.map s).range →* ℂˣ)
    (H : Subgroup (rationalPoints G)) :
    rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H =
      rationalCuspidalCentralLevelSpan hK'c hPK' τ muA χ H :=
  congrArg (Submodule.span ℂ)
    (rationalCuspidalCentralLevelImage_eq_of_closedHeights hKc hPK hK'c hPK' ρ τ hρ hτ muA χ H)

/-- **Proposition VIII.4.1 at every compact and height from one operator.** For one group with
the structural data of `RationalCuspidalCentralProjectionFiniteStatement`, an operator with the
degree-zero laws on the Schwartz space for one Iwasawa compact `K'` and one closed matrix
height `τ` gives both conclusions at every Iwasawa compact `K` and every closed matrix height
`ρ`: the carrier of the actual central level span is the raw level image and the span is finite
dimensional. -/
theorem IsRationalDegreeZeroOperator.centralProjectionFinite_of_closedHeights
    (hG : IsConnectedReductive G) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (hρ : IsClosedSubgroup ρ) (hτ : IsClosedSubgroup τ) (hs : IsSplitComponent s)
    {μG : Measure (rationalPoints G)} [μG.IsHaarMeasure]
    {P : RationalSchwartzSpace hK'c hPK' τ →ₗ[ℂ] RationalSchwartzSpace hK'c hPK' τ}
    (hP : IsRationalDegreeZeroOperator hK'c hPK' τ μG P)
    (muA : Measure (rationalPoints.map s).range) [muA.IsHaarMeasure]
    (χ : (rationalPoints.map s).range →* ℂˣ) (hχc : Continuous χ) (hχ : IsUnitaryCharacter χ)
    (H : OpenSubgroup (rationalPoints G)) (hHc : IsCompact (H : Set (rationalPoints G))) :
    (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup :
        Set (rationalPoints G → ℂ)) =
        rationalCuspidalCentralLevelImage hKc hPK ρ muA χ H.toSubgroup ∧
      FiniteDimensional ℂ (rationalCuspidalCentralLevelSpan hKc hPK ρ muA χ H.toSubgroup) := by
  rw [rationalCuspidalCentralLevelSpan_eq_of_closedHeights hKc hPK hK'c hPK' ρ τ hρ hτ muA χ
      H.toSubgroup,
    rationalCuspidalCentralLevelImage_eq_of_closedHeights hKc hPK hK'c hPK' ρ τ hρ hτ muA χ
      H.toSubgroup]
  exact hP.centralProjectionFinite hK'c hPK' τ hG hi hν hτ hs muA χ hχc hχ H hHc

end Rational

/-- **Proposition VIII.4.1 from degree-zero operators at special-vertex compacts.** If every
connected reductive group carries an operator with the degree-zero laws for the mass-one Haar
measure of each special-vertex compact `K` and each closed matrix height integral on `K`
(`RationalSourceDegreeZeroOperatorExistenceStatement`), then
`RationalCuspidalCentralProjectionFiniteStatement` holds at every Iwasawa compact and every
closed matrix height. -/
def RationalSourceDegreeZeroCentralFiniteReductionStatement : Prop :=
  RationalSourceDegreeZeroOperatorExistenceStatement.{u} →
    RationalCuspidalCentralProjectionFiniteStatement.{u}

set_option maxRecDepth 4096 in
/-- Proof of `RationalSourceDegreeZeroCentralFiniteReductionStatement`: choose the special
packet compact `L` at the given torus and cocharacter and a basis change `ρ.conjugate g` that
is closed and integral on `L`, and apply
`IsRationalDegreeZeroOperator.centralProjectionFinite_of_closedHeights` to the operator supplied
there. -/
theorem rationalSourceDegreeZeroCentralFiniteReduction :
    RationalSourceDegreeZeroCentralFiniteReductionStatement.{u} := by
  intro hex F _ _ _ _ G _ _ hG S i hi ν hν K hKc hPK N _ ρ hρ T s hs muA _ χ hχc hχ H hHc
  obtain ⟨L, hLc, hLv, hLprod, -⟩ := hasSpecialPacketCompact hi ν hG hν
  have hPL : IsIwasawaPair (standardParabolicPoints i ν ∅) L.toSubgroup :=
    isIwasawaPair_of_pointProductEqualities (hLprod.2.2.1 ∅ (Set.empty_subset _))
  obtain ⟨g, hρg, hLg⟩ := rationalCompactHeightAdaptation F G N ρ hρ L.toSubgroup hLc
  obtain ⟨P, hP⟩ := hex F G hG S i hi ν hν L hLc hPL hLv N (ρ.conjugate g) hρg hLg
  exact hP.centralProjectionFinite_of_closedHeights hKc hPK hLc hPL ρ (ρ.conjugate g) hG hi hν
    hρ hρg hs muA χ hχc hχ H hHc

end Langlands.HarishChandraSchwartz

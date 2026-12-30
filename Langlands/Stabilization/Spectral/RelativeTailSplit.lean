import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.TraceFormula.TwistedDiscrete.TruncationCompression
import Langlands.Global.AdelicParabolicQuotientSplitPairing
import Langlands.Global.AdelicTwistedPairingConvergence

/-! # Split coordinates for the relative parabolic expansion of the truncation tail -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate InnerProductSpace NNReal
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- The proper chambers contribute pairings of two relatively truncated
sections at the same split coordinate. The positive normalizations are
independent of the truncation parameter and the represented rows. -/
def RelativeTailSplitStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓓 : InductionData F G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)),
    (∀ J : ArthurTruncation.StandardIndex 𝓓.hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) 𝓓.K) →
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j 𝓓.K) →
  ∃ c : ℝ, ∃ w : Finset (characterLattice T) → ℝ≥0, (∀ S, 0 < w S) ∧
  ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
  ∀ {n m : ℕ} {X : Fin n → smoothModel F 𝓓.d} {Y : Fin m → smoothModel F 𝓓.d}
    {U W : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x y : Lp ℂ 2 (canonicalMeasure F G)}
    {s t : ℝ} {f g : FinitePlotSmoothRationalFunctions F G},
    RepresentsEigenrow 𝓓 X U x s f → RepresentsEigenrow 𝓓 Y W y t g →
    let roots := simpleFinset ν 𝓓.hG hi
    let proper := roots.powerset.erase roots
    let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
    let J := fun S : Finset (characterLattice T) => fam.finsetIndex S
    let B := fun S => fam.relativeSimpleRoots (J S) → ℝ
    let L := fun S => normOneSubgroup F (fam.M (J S)) × 𝓓.K
    let dL := fun S => fam.leviCompactMeasure (J S) (isIwasawaCompact_familyBot 𝓓.hG hi hν hK)
    let a := fun S (u : B S) => fam.relativeSplitPoint (J S) ((fam.relativeSplitCoordinatesEquiv (J S)).symm u)
    let z := fun S (u : B S) (l : L S) => a S u *
      (AdelicGroupPoints.map F (fam.M (J S)) G (fam.l (J S) ≫ fam.p (J S)) l.1.val * l.2.val)
    let τ := fun S (u : B S) => (ArthurRelative.tau 𝓓.hG hi ν D S (simpleRelativeRoots i ν)
      (height hi hK hρ (a S u) - Tp) : ℂ)
    let Λ := fun S (v : FinitePlotSmoothRationalFunctions F G) =>
      relativeTruncation 𝓓.hG hi D hK hρ S Tp (evaluate F G v.val)
    let innerTerm := fun S (u : B S) (l : L S) =>
      τ S u * (Λ S g (z S u l) * conj (Λ S f (z S u l)))
    let outerTerm := fun S (u : B S) => (fam.relativeSplitCoordinateDensity (J S) u).toReal •
      ∫ l, innerTerm S u l ∂dL S
    (∀ S ∈ proper, (∀ᵐ u ∂(volume : Measure (B S)), Integrable (innerTerm S u) (dL S)) ∧
      Integrable (outerTerm S)) ∧
      ∀ (E : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [CompleteSpace E],
      IsCanonicalTruncation 𝓓.hG hi D hK hρ Tp E →
      ⟪x, y - E.starProjection y⟫_ℂ = ∑ S ∈ proper, (w S : ℂ) * ∫ u, outerTerm S u

end Langlands.Stabilization.Spectral

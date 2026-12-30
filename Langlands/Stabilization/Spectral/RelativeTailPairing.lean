import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows
import Langlands.TraceFormula.TwistedDiscrete.TruncationCompression

/-! # Relative truncations in a one-sided tail pairing -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate InnerProductSpace
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- A common threshold for the positive chamber expansion of the pairing against
an Arthur tail. The relative truncation is retained on every proper face. -/
def RelativeTailPairingStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓓 : InductionData F G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (hi : IsMaximalSplitTorus i) (_hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅)),
    (∀ J : ArthurTruncation.StandardIndex 𝓓.hG hi ν,
      IsIwasawaCompact (Standard.parabolicHom i ν J.roots) 𝓓.K) →
    (∀ (T₀ : CommGroupScheme (Spec (CommRingCat.of F))) (j : T₀ ⟶ T),
      AdelicSiegelFactors.IsSiegelAlgebraicSetup F G T i ν T₀ j →
        AdelicSiegelFactors.IsPositiveTorusCompatible F G T i ν T₀ j 𝓓.K) →
  ∃ c : ℝ, ∀ Tp : V T, (∀ α ∈ simpleRelativeRoots i ν, c < eval T α Tp) →
  ∀ {n m : ℕ} {X : Fin n → smoothModel F 𝓓.d} {Y : Fin m → smoothModel F 𝓓.d}
    {U W : OpenSubgroup (FiniteAdelicGroupPoints F G)} {x y : Lp ℂ 2 (canonicalMeasure F G)}
    {s t : ℝ} {f g : FinitePlotSmoothRationalFunctions F G},
    RepresentsEigenrow 𝓓 X U x s f → RepresentsEigenrow 𝓓 Y W y t g →
    let roots := simpleFinset ν 𝓓.hG hi
    let proper := roots.powerset.erase roots
    let kernel := fun (S : Finset (characterLattice T)) (z : AdelicGroupPoints F G) =>
      relativeTruncation 𝓓.hG hi D hK hρ S Tp (evaluate F G g.val) z *
        (ArthurRelative.tau 𝓓.hG hi ν D S (simpleRelativeRoots i ν)
          (height hi hK hρ z - Tp) : ℂ) * conj (evaluate F G f.val z)
    let p := fun S : Finset (characterLattice T) => Standard.parabolicHom i ν (S : Set (characterLattice T))
    let dP := fun S => LeftCosetSpace.haarQuotientMeasure (parabolicRationalNormOneSubgroup (p S))
      (isDiscrete_parabolicRationalNormOneSubgroup (p S))
    (∀ S ∈ proper, Integrable (fun q => kernel S q.out.val) (dP S)) ∧
      ∀ (E : Submodule ℂ (Lp ℂ 2 (canonicalMeasure F G))) [CompleteSpace E],
      IsCanonicalTruncation 𝓓.hG hi D hK hρ Tp E →
      ⟪x, y - E.starProjection y⟫_ℂ = ∑ S ∈ proper, ∫ q, kernel S q.out.val ∂dP S

end Langlands.Stabilization.Spectral

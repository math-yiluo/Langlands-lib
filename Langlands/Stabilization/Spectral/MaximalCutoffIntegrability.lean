import Langlands.TraceFormula.TwistedDiscrete.ResidualAutomorphicRows

/-! # The one-sided maximal cutoff for automorphic eigenrow representatives -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2200000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical ComplexConjugate
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Archimedean
open Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- For two represented eigenrows the one-sided kernel at a maximal
proper parabolic is integrable if all strictly smaller constant terms
of the row to which the cutoff is applied vanish. -/
def MaximalCutoffIntegrabilityStatement : Prop :=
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
  ∀ S : Finset (characterLattice T), S ⊆ simpleFinset ν 𝓓.hG hi →
    (simpleFinset ν 𝓓.hG hi).card - S.card = 1 →
    (∀ I : Finset (characterLattice T), I ⊂ S →
      ∀ z, constantTerm F i ν I (evaluate F G g.val) z = 0) →
    let p := Standard.parabolicHom i ν (S : Set (characterLattice T))
    Integrable (fun q : LeftCosetSpace (parabolicRationalNormOneSubgroup p) =>
      Idempotence.cutoffKernel 𝓓.hG hi D hK hρ S Tp (evaluate F G g.val) q.out.val *
        conj (evaluate F G f.val q.out.val))
      (LeftCosetSpace.haarQuotientMeasure _ (isDiscrete_parabolicRationalNormOneSubgroup p))

end Langlands.Stabilization.Spectral

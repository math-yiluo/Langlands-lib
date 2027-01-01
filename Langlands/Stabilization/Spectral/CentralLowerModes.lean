import Langlands.TraceFormula.TwistedDiscrete.LowerFaceTrace
import Langlands.TraceFormula.Ordinary.ConstantTermCenterBound

/-! # Lower face estimates for eigenfunctions of the center -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5000
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions Langlands.QuotientIntegration
open Langlands.TraceFormula.TwistedDiscrete Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete Langlands.TraceFormula.Ordinary

namespace Langlands.Stabilization.Spectral

variable {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
  [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]

/-- A constant term on a face of minimum cardinality among the nonzero
constant terms, allowing also a zero image. The representative is a joint
eigenfunction for the archimedean center. -/
def IsCentralFaceTerm (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (J : Langlands.Global.StandardIndex F G fam.i fam.ν) {n : ℕ} (X : Fin n → smoothModel F D.d)
    (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) (s : ℝ) (ψ : AdelicGroupPoints F G → ℂ) : Prop :=
  ∃ (x : Lp ℂ 2 (canonicalMeasure F G)) (f : FinitePlotSmoothRationalFunctions F G),
    x ∈ discreteEigenblock D.hsmooth (normOneTangent D.hsmooth D.hG ∘ X)
      (canonicalL2RightAction F G centralSplitTorusCharacter D.hG) U s ∧
    RepresentsEigenrow D X U x s f ∧ IsCenterEigenfunction D.hsmooth D.hcalc (evaluate F G f.val) ∧
    (∀ I : Langlands.Global.StandardIndex F G fam.i fam.ν, I.val.ncard < J.val.ncard →
      fam.constantTerm I (evaluate F G f.val) = 0) ∧
    ψ = fam.constantTerm J (evaluate F G f.val)

/-- A common list of normalized exponents in relative coroot coordinates.
Only the cardinality of the list is bounded. -/
def HasCentralFaceExponents (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (J : Langlands.Global.StandardIndex F G fam.i fam.ν) {n : ℕ} (X : Fin n → smoothModel F D.d)
    (U : OpenSubgroup (FiniteAdelicGroupPoints F G)) : Prop :=
  ∃ (C : ℝ) (k : ℕ), 0 ≤ C ∧ ∀ R : ℝ, 1 ≤ R →
    ∃ B : Finset ((fam.relativeSimpleRoots J → ℝ) →ₗ[ℝ] ℂ), (B.card : ℝ) ≤ C * R ^ k ∧
      ∀ (s : ℝ) ψ, ‖(s : ℂ)‖ ≤ R → IsCentralFaceTerm D fam J X U s ψ →
        ∃ (S : Finset (ComplexCharacterParameter F (fam.P J)))
          (c : ComplexCharacterParameter F (fam.P J) → AdelicGroupPoints F G → ℂ),
          ψ = ∑ lam ∈ S, c lam ∧ (∀ lam ∈ S, fam.HasExponent J lam (c lam)) ∧
          ∀ lam ∈ S, c lam ≠ 0 →
            (complexParameterPairing F (fam.P J) lam).comp (corootHeight fam J) ∈ B

/-- The lower stages of the constant term filtration need a count of
distinct normalized exponents only for central eigenfunctions. -/
def CentralLowerModesStatement : Prop :=
  ∀ (F : Type) [Field F] [NumberField F] (G : GroupScheme (Spec (CommRingCat.of F)))
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (T : CommGroupScheme (Spec (CommRingCat.of F))) (i : T.toGrp ⟶ G) [Mono i.hom.hom.left]
    (ν : cocharacterLattice T) (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : InductionData F G) (n : ℕ) (X : Fin n → smoothModel F D.d) (J : Finset (Fin n)),
    let fam := StandardParabolicFamily.ofMaximalSplitTorus D.hG i hi ν hν
    IsCorootCountingFrame D X J → IsMaximalFaceCompact hi hν D →
    HasMaximalSectorCount D hi ν X → InducingRadialStatement →
    (∀ Q : Langlands.Global.StandardIndex F G i ν,
      Q.val.ncard + 2 ≤ (simpleRelativeRoots i ν).ncard →
        CanonicalDiscreteTraceClass (fam.isCompatible Q).levi.isConnectedReductive) →
    (∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}, finiteLevel U ≤ D.K →
      IsCompact (U : Set (FiniteAdelicGroupPoints F G)) →
      ∀ Q : Langlands.Global.StandardIndex F G i ν,
        Q.val.ncard + 2 ≤ (simpleRelativeRoots i ν).ncard →
          HasCentralFaceExponents D fam Q X U) →
    CanonicalDiscreteTraceClass D.hG

end Langlands.Stabilization.Spectral

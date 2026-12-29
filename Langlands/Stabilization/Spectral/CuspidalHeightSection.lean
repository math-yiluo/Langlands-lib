import Langlands.TraceFormula.TwistedDiscrete.MinimalHeightSection

/-! # Inducing forms from constant terms with vanishing smaller terms -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2400000

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Stabilization.Spectral

/-- The constant term at any standard parabolic with all strictly smaller
constant terms zero gives a cuspidal inducing form at every fixed height. -/
def CuspidalHeightSectionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F]
    {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (J : StandardIndex F G fam.i fam.ν) (hK : IsIwasawaCompact (fam.p J) D.K)
    (_hI : IsIwasawaCompact (fam.p fam.bot) D.K)
    (_hM : ∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (D.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom))
    (f : ContinuousRationalFunctions F G),
    let φ := evaluate F G f
    IsAutomorphicFunctionOn F G D.hsmooth D.hcalc (rationalSubgroup F G)
      (D.K.comap (ofInfinite F G).toMonoidHom) D.rho φ →
    (∀ I, I < J → fam.constantTerm I φ = 0) →
    ∀ b : RealCharacterDual F (fam.P J),
      let u := heightSection fam J hK (fam.constantTerm J φ) b
      fam.IsCuspidalAlong J u ∧ u ∈ inducingForms (InducingParabolic.ofStandard D fam J hK) ∧
        ∃ B : ℝ, ∀ (m : normOneSubgroup F (fam.M J)) (k : D.K),
          ‖u (AdelicGroupPoints.map F (fam.M J) G (fam.l J ≫ fam.p J) m.val * k.val)‖ ≤ B

end Langlands.Stabilization.Spectral

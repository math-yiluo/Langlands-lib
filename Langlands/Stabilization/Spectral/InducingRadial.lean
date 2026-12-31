import Langlands.Stabilization.Spectral.CorootRadial
import Langlands.Stabilization.Spectral.CuspidalHeightSection
import Langlands.TraceFormula.TwistedDiscrete.InducedRadialForms

/-! # The radial equation in the discrete inducing space -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 5500

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.Global.InfiniteAdelicGroupPoints Langlands.Global.RestrictionSplitCentre
open Langlands.Automorphic.GroupSchemeFunctions
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- When all strict subface constant terms vanish, the normalized sections
satisfy the coroot equation in the inducing space at parameter zero. -/
def InducingRadialStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (D : InductionData F G) (fam : StandardParabolicFamily F G)
    (Q : StandardIndex F G fam.i fam.ν) (hK : IsIwasawaCompact (fam.p Q) D.K),
    IsIwasawaCompact (fam.p fam.bot) D.K →
    (∀ L, IsMaximalCompactSubgroup F (fam.M L)
      (D.K.comap (AdelicGroupPoints.map F (fam.M L) G (fam.l L ≫ fam.p L)).toMonoidHom)) →
    ∀ {n d : ℕ} {X : Fin n → smoothModel F D.d}
      {v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)},
      CorootHeightEquation (D := D) X fam Q hK v →
      ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
        {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G},
        RepresentsEigenrow D X U x s f →
        (∀ I, I < Q → fam.constantTerm I (evaluate F G f.val) = 0) →
        let Y := InducingParabolic.ofStandard D fam Q hK
        let B := fam.relativeSimpleRoots Q → ℝ
        let ψ := fam.constantTerm Q (evaluate F G f.val)
        let u := fun b => heightSection fam Q hK ψ (corootHeight fam Q b)
        ∃ a : B → Y.Space, (∀ b, Y.IsSection (a b) (u b)) ∧
          (∀ b w : B, let p := fun t : ℝ => b + t • w
            ContDiff ℝ 2 (fun t => a (p t)) ∧ ∀ t,
              Y.Represents (deriv (fun r => a (p r)) t)
                (fun g => deriv (fun r => u (p r) g) t) ∧
              Y.Represents (deriv (deriv (fun r => a (p r))) t)
                (fun g => deriv (deriv (fun r => u (p r) g)) t)) ∧
          ∀ ρ : Representation ℂ (AdelicGroupPoints F G) Y.Space, Y.IsRightAction ρ →
            (∀ b k, k ∈ U → ofFinite F G k ∈ D.K → ρ (ofFinite F G k) (a b) = a b) ∧
            ∀ b, HasEllipticImage D.hsmooth (normOneTangent D.hsmooth D.hG ∘ X) ρ (a b)
              ((s : ℂ) • a b + ∑ j, deriv (deriv (fun t : ℝ => a (b + t • v j))) 0)

end Langlands.Stabilization.Spectral

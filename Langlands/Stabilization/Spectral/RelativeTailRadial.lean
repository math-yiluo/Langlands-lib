import Langlands.Stabilization.Spectral.TruncatedRadial
import Langlands.TraceFormula.TwistedDiscrete.RelativeTailHilbert
import Langlands.TraceFormula.TwistedDiscrete.InducedBoundaryMap

/-! # Hilbert radial equation for the relative truncation tail -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 5500
set_option backward.isDefEq.respectTransparency false

open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.GroupScheme
open Langlands.GroupScheme.RealTorusSpace Langlands.Automorphic.GroupSchemeFunctions
open Langlands.Global.ArthurTruncation Langlands.Global.ArthurParabolicSpaces
open Langlands.Global.RestrictionSplitCentre Langlands.Global.InfiniteAdelicGroupPoints
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Stabilization.Spectral

/-- The real derivatives of the relative tail section in L² have the
pointwise derivative representatives. The elliptic equation passes to this
space, and on a cuspidal layer the profile is the inducing boundary value. -/
def RelativeTailRadialStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffineHom G.X.hom] [IsAffine G.X.left] [LocallyOfFiniteType G.X.hom]
    (𝓓 : InductionData F G) {T : CommGroupScheme (Spec (CommRingCat.of F))}
    {i : T.toGrp ⟶ G} [Mono i.hom.hom.left] {ν : cocharacterLattice T}
    (hi : IsMaximalSplitTorus i) (hν : IsGenericCocharacter i ν)
    (D : RelativeRootReflectionData i) (hK : IsIwasawaCompact (Standard.parabolicHom i ν ∅) 𝓓.K)
    (hρ : Function.Bijective (restrictToTorus F i ν ∅))
    (S : Finset (characterLattice T)), S ⊆ simpleFinset ν 𝓓.hG hi →
    let fam := StandardParabolicFamily.ofMaximalSplitTorus 𝓓.hG i hi ν hν
    let Q := fam.finsetIndex S
    ∀ (hP : IsIwasawaCompact (fam.p Q) 𝓓.K) (Tp : V T)
      {n d : ℕ} {X : Fin n → smoothModel F 𝓓.d}
      {v : Module.Basis (Fin d) ℝ (fam.relativeSimpleRoots Q → ℝ)},
      CorootHeightEquation X fam Q hP v →
      ∀ {U : OpenSubgroup (FiniteAdelicGroupPoints F G)}
        {x : Lp ℂ 2 (canonicalMeasure F G)} {s : ℝ} {f : FinitePlotSmoothRationalFunctions F G},
        RepresentsEigenrow 𝓓 X U x s f →
        let Λ := relativeTruncation 𝓓.hG hi D hK hρ S Tp
        let z := fun y : normOneSubgroup F (fam.M Q) × 𝓓.K =>
          AdelicGroupPoints.map F (fam.M Q) G (fam.l Q ≫ fam.p Q) y.1.val * y.2.val
        let ψ := fam.constantTerm Q (evaluate F G f.val)
        let u := fun b => heightSection fam Q hP ψ (corootHeight fam Q b)
        let B := fam.relativeSimpleRoots Q → ℝ
        let dY := fam.leviCompactMeasure Q (isIwasawaCompact_familyBot 𝓓.hG hi hν hK)
        let H := Lp ℂ 2 dY
        let Y := InducingParabolic.ofStandard 𝓓 fam Q hP
        let Kinf := 𝓓.K.comap (ofInfinite F G).toMonoidHom
        ∀ W : B → H, IsRelativeTailSection 𝓓 hi hν D hK hρ S Tp f W →
          ∃ ha : ∀ b, fam.IsAutomorphicOn 𝓓.hsmooth Kinf 𝓓.rho Q (u b),
            (∀ b, ⇑(W b) =ᵐ[dY] fun y => Λ (u b) (z y)) ∧
            (∀ b w : B, let p := fun t : ℝ => b + t • w
              ContDiff ℝ 2 (fun t => W (p t)) ∧ ∀ t,
                (⇑(deriv (fun r => W (p r)) t) =ᵐ[dY]
                  fun y => deriv (fun r => Λ (u (p r)) (z y)) t) ∧
                (⇑(deriv (deriv (fun r => W (p r))) t) =ᵐ[dY]
                  fun y => deriv (deriv (fun r => Λ (u (p r)) (z y))) t)) ∧
            (∀ b, ⇑((s : ℂ) • W b + ∑ j, deriv (deriv (fun t : ℝ => W (b + t • v j))) 0) =ᵐ[dY]
              fun y => Λ (sliceEllipticAction 𝓓.hsmooth 𝓓.hcalc
                (normOneTangent 𝓓.hsmooth 𝓓.hG ∘ X) (ha b).2.1) (z y)) ∧
            ((∀ I, I < Q → fam.constantTerm I (evaluate F G f.val) = 0) →
              ∀ b (a : Y.Space), Y.IsSection a (u b) →
                ∀ L : Y.Space →L[ℂ] H, Y.IsBoundaryRestriction L → W b = L a)

end Langlands.Stabilization.Spectral

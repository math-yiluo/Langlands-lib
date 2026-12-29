import Langlands.Stabilization.Local.WeightedPadic.TemperedOmega
import Langlands.Endoscopy.SimultaneousTransfer.MatchingRows
import Langlands.BaseChange.TwistedCharacter.Saturation
import Langlands.HarmonicAnalysis.HarishChandraSchwartz.RationalXiSquareIntegrable

/-! # Twisted distribution density and covariance of tempered traces -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy.SimultaneousTransfer HarmonicAnalysis BaseChange
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u v

/-- Waldspurger §5.5, Remark (2), in the rational chart and with the full
centralizer measure of §4.2. The pullback uses `x y θ(x)⁻¹`. -/
def TwistedDensityStatement : Prop :=
  ∀ {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F),
    AdmissibleCharacter M → ∀ T : Distribution (rationalPoints M.G),
    (∀ (x : rationalPoints M.G) (f : SchwartzBruhat (rationalPoints M.G)),
      T (Hecke.TestFunction.pullback
        (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f) =
          (M.D.ω x : ℂ) * T f) →
    ∀ f : SchwartzBruhat (rationalPoints M.G),
      (∀ p : Regular M.α, M.D.fullIntegral p f = 0) → T f = 0

/-- Covariance under simultaneous twisting of the group argument and the
intertwining law, with trivial modular character at the translating element. -/
theorem twistedDistribution_pullback_of_intertwines
    {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [T2Space G] [LocallyCompactSpace G] [TotallyDisconnectedSpace G]
    [MeasurableSpace G] [BorelSpace G] (dg : Measure G) [dg.IsHaarMeasure]
    {V : Type u} [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ G V) (hρ : IsAdmissible ρ) (A : Module.End ℂ V)
    (θ : G →* G) (x : G) (c : ℂ) (hmod : Measure.modularCharacter (θ x) = 1)
    (hA : ∀ v, ρ (θ x) (A v) = c • A (ρ x v)) (f : SchwartzBruhat G) :
    twistedDistribution dg ρ hρ A
      (Hecke.TestFunction.pullback (twistedConjugationHomeomorph θ x) f) =
        c * twistedDistribution dg ρ hρ A f := by
  let E : V ≃ₗ[ℂ] V :=
    { ρ x⁻¹ with
      invFun := ρ x
      left_inv := ρ.self_inv_apply x
      right_inv := ρ.inv_self_apply x }
  let T := Character.finiteRankIntegratedAction dg ρ hρ f
  let T' := Character.finiteRankIntegratedAction dg ρ hρ
    (Hecke.TestFunction.pullback (twistedConjugationHomeomorph θ x) f)
  have he : (⟨T'.val.comp A, T'.property.comp_right A⟩ : finiteRankEnd V) =
      c • FiniteRankEnd.conjugate E ⟨T.val.comp A, T.property.comp_right A⟩ := by
    apply Subtype.ext
    ext v
    change Hecke.integratedAction dg ρ hρ.1
        (Hecke.TestFunction.pullback (twistedConjugationHomeomorph θ x) f) (A v) =
      c • ρ x⁻¹ (Hecke.integratedAction dg ρ hρ.1 f (A (ρ x v)))
    rw [integratedAction_twistedConjugation dg ρ hρ, Distribution.renardModular_eq_inv,
      hmod, inv_one, NNReal.coe_one, Complex.ofReal_one, one_smul, hA, map_smul, map_smul]
  rw [twistedDistribution_apply, twistedDistribution_apply]
  change FiniteRankEnd.trace (⟨T'.val.comp A, T'.property.comp_right A⟩ : finiteRankEnd V) = _
  rw [he, map_smul, FiniteRankEnd.trace_conjugate, smul_eq_mul]

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M : SourceSpace F}

/-- Right covariance of the operator gives the direct character on the test
`fˣ` of §5.5, which is the test of §2.5 with parameter `x⁻¹`. -/
theorem TemperedOmega.trace_pullback (τ : TemperedOmega.{u} M) (x : rationalPoints M.G)
    (f : SchwartzBruhat (rationalPoints M.G)) :
    τ.trace (Hecke.TestFunction.pullback
      (twistedConjugationHomeomorph (rationalPoints.map M.α.hom) x) f) =
        (M.D.ω x : ℂ) * τ.trace f :=
  twistedDistribution_pullback_of_intertwines M.D.dg τ.π.representation τ.admissible
    τ.A.toLinearMap (rationalPoints.map M.α.hom) x (M.D.ω x : ℂ)
    (HarishChandraSchwartz.rationalPoints_modularCharacter_eq_one M.D.reductive _)
    (τ.intertwines x) f

/-- The full regular orbital kernel annihilates tempered traces given twisted
invariant distribution density. -/
theorem trace_eq_zero_of_fullIntegral_eq_zero (density : TwistedDensityStatement)
    {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] (M : SourceSpace F)
    (hω : AdmissibleCharacter M) (f : SchwartzBruhat (rationalPoints M.G))
    (hf : ∀ p : Regular M.α, M.D.fullIntegral p f = 0) (τ : TemperedOmega.{u} M) :
    τ.trace f = 0 :=
  density M hω τ.trace τ.trace_pullback f hf

end Langlands.Stabilization.Local.WeightedPadic

#check Langlands.Stabilization.Local.WeightedPadic.TwistedDensityStatement
#check Langlands.Stabilization.Local.WeightedPadic.trace_eq_zero_of_fullIntegral_eq_zero

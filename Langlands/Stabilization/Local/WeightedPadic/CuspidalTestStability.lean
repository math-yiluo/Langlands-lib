import Langlands.Stabilization.Local.WeightedPadic.CuspidalSeparationInputs
import Langlands.Stabilization.Local.WeightedPadic.TwistedInductionProof
import Langlands.Stabilization.Local.WeightedPadic.RationalHeightsProof
import Langlands.Stabilization.Local.HeightCutoffProof
import Langlands.BaseChange.TwistedCharacter.CentralSlices
import Langlands.GroupScheme.Rational.LeviSplitComponentCentralizerProof
import Langlands.GroupScheme.Rational.RationalCenterComparisonProof
import Langlands.GroupScheme.Rational.SplitComponentProof
import Langlands.GroupScheme.Rational.LeviFactorization

/-! # Stability of the test annihilator of each induction layer -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral HarmonicAnalysis
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected

universe u

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {M N : SourceSpace F}
  (Q : SourceLevi M N)
  {E : Type} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}
  (d : Weighted.HeightImage N.α ≃+ Λ) (τ : TemperedOmega.{u} N)
  (R : ∀ s, sections Q d τ 0 ≃ₗ[ℂ] sections Q d τ s)
  (P : InducedAction Λ (rationalPoints M.G) (sections Q d τ 0))

private theorem center_lift (z : rationalPoints M.G) (hz : z ∈ Subgroup.center _) :
    ∃ m : Subgroup.center (rationalPoints N.G), Q.L.chart.i m.val = z := by
  obtain ⟨A, a, ha⟩ := (splitComponentStatement F N.G N.D.reductive).1
  have hz' : z ∈ schemeCenterPoints M.G := (rationalCenterComparison F M.G M.D.reductive).ge hz
  have hc := center_le_torusCentralizer (a ≫ Q.L.levi ≫ Q.L.incl) (Over.mk (𝟙 _)) hz'
  rw [leviSplitComponentCentralizer F M.G M.D.reductive _ _ _ _ Q.L.parabolic Q.L.rational
    A a ha] at hc
  obtain ⟨m, hm⟩ := SubgroupFunctor.mem_range.mp hc
  have he : Q.L.chart.i m = z := by rw [Q.L.points]; exact hm
  refine ⟨⟨m, Subgroup.mem_center_iff.mpr fun g => ?_⟩, he⟩
  apply Q.L.chart.inj
  rw [map_mul, map_mul, he, Subgroup.mem_center_iff.mp hz]

private theorem central_action (hi : τ.π.IsIrreducible) (hP : Induces Q d τ R P)
    (s : RealTorus Λ) (z : rationalPoints M.G) (hz : z ∈ Subgroup.center _) :
    ∃ c : ℂ, ∀ v, P.ρ s z v = c • v := by
  obtain ⟨m, hm⟩ := center_lift Q z hz
  let j := Representation.IntertwiningMap.id τ.π.representation
  obtain ⟨χ, _⟩ := (τ.tempered τ.π τ.π j j Function.injective_id Function.surjective_id hi).2
  refine ⟨inducingFactor Q d s m.val * (χ.character m : ℂ), fun v => ?_⟩
  apply (R s).injective
  apply Subtype.ext
  funext x
  rw [hP.1, Subgroup.mem_center_iff.mp hz x, map_smul]
  have he := (R s v).property.2 m.val 1 x
  rw [hm, OneMemClass.coe_one, mul_one, χ.acts, smul_smul] at he
  exact he

variable [CharZero F]
  {B : Type} [AddCommGroup B] [Module ℝ B] {Γ : AddSubgroup B}
  (e : Weighted.HeightImage M.α ≃+ Γ)

private theorem inducing_multiply (hM : AdmissibleCharacter M) (hd : FullLattice Λ)
    (hR : SameRestriction Q d τ R) (hP : Induces Q d τ R P) (he : FullLattice Γ)
    (f : Tests M) (hf : ∀ t, inducingTrace (M := M) P t f = 0) (s : RealTorus Λ)
    (b : Γ → ℂ) : inducingTrace (M := M) P s (multiply e b f) = 0 := by
  let D := basedAmbient Q e
  obtain ⟨pull, hp, _⟩ := existsUnique_dualProjection hd (projectLinear Q d e)
  have htw := (((twistedInduction Q d τ hM hd).2 R hR).2 P hP).2.2.2.2 e pull he hp
  obtain ⟨σ, ⟨hσ, hprob⟩, _⟩ := (spectralMeasure Γ he).2.2.1
  have hz : BaseChange.twistedDistribution M.D.dg (P.ρ s) (P.admissible s) (P.origin s) f = 0 := hf s
  have heig : ∀ t, imaginaryTrace D.linear D.loc D.origin M.D.dg (P.ρ s) (P.admissible s)
      (P.origin s) t f = phase 0 t *
        BaseChange.twistedDistribution M.D.dg (P.ρ s) (P.admissible s) (P.origin s) f := by
    intro t
    rw [hz, mul_zero]
    have hu := hf (s + pull t)
    change BaseChange.twistedDistribution M.D.dg (P.ρ (s + pull t))
      (P.admissible (s + pull t)) (P.origin (s + pull t)) f = 0 at hu
    obtain ⟨ha, ho⟩ := htw s t
    rw [ho] at hu
    revert hu
    generalize P.admissible (s + pull t) = h
    revert h
    rw [ha]
    exact fun _ h => h
  let b' := fun y => b (y + e ((Weighted.twistedHeight M.α).height Q.L.z))
  have hcut := ((heightCutoff σ he D.linear D.loc D.origin M.D.dg (P.ρ s) (P.admissible s)
    (P.origin s) f).2 0).mp heig b'
  have hmul : heightMultiply D.linear D.loc D.origin b' f = multiply e b f := by
    apply Subtype.ext
    funext g
    change b' (D.height g) * f g = b ((heightCoordinates (Weighted.twistedHeight M.α) e 0).height g) * f g
    simp only [b', D, basedAmbient, HeightChart.height, heightCoordinates]
    congr 2
    abel
  rw [hz, mul_zero, hmul] at hcut
  exact hcut

/-- The full annihilator is stable for all bounds on inducing dimension. -/
theorem stability : Stability.{u} := by
  intro F _ _ _ _ _ M hM n f hf
  constructor
  · intro B _ _ Γ e he b
    change below.{u} M n ≤ LinearMap.ker (Module.Dual.eval ℂ (Tests M) (multiply e b f))
    apply Submodule.span_le.mpr
    rintro _ ⟨N, Q, hdim, hN, E, hE, mE, Λ, d, hd, τ, hi, R, P, hR, hP, s, rfl⟩
    exact inducing_multiply Q d τ R P e hM hd hR hP he f (fun t => hf _ (Submodule.subset_span
      ⟨N, Q, hdim, hN, E, hE, mE, Λ, d, hd, τ, hi, R, P, hR, hP, t, rfl⟩)) s b
  · intro z hz
    change below.{u} M n ≤ LinearMap.ker (Module.Dual.eval ℂ (Tests M) (GroupAction.leftTests z f))
    apply Submodule.span_le.mpr
    rintro _ ⟨N, Q, hdim, hN, E, hE, mE, Λ, d, hd, τ, hi, R, P, hR, hP, s, rfl⟩
    obtain ⟨c, hc⟩ := central_action Q d τ R P hi hP s z hz
    change BaseChange.twistedDistribution M.D.dg (P.ρ s) (P.admissible s) (P.origin s)
      (Hecke.TestFunction.leftTranslate z f) = 0
    rw [BaseChange.twistedDistribution_leftTranslate_of_smul _ _ _ _ hc]
    change c * inducingTrace (M := M) P s f = 0
    rw [hf _ (Submodule.subset_span ⟨N, Q, hdim, hN, E, hE, mE, Λ, d, hd, τ, hi, R, P, hR, hP,
        s, rfl⟩), mul_zero]

end Langlands.Stabilization.Local.WeightedPadic.TraceImage.Separation

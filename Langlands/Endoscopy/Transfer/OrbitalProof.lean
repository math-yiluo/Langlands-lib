import Langlands.Endoscopy.Transfer.Orbital
import Langlands.Endoscopy.SimultaneousTransfer.SemisimpleOrbitProper
import Langlands.Endoscopy.SimultaneousTransfer.WeightedIntegrable
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.AdjointPower
import Langlands.Endoscopy.SimultaneousTransfer.StableCovariance

/-! # Proof of the comparison of raw orbital integrals

This file proves `OrbitalStatement`: the trivial-character full-stabilizer integrals are the
trace formula integrals, the source integrals converge on the neutral and full quotients with
the component index identity and the vanishing for a nontrivial stabilizer character, and the
auxiliary integrals converge with stable sums covariant under central translation for arbitrary
transversals. -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer
open Langlands.GroupScheme QuotientIntegration HarmonicAnalysis SimultaneousTransfer
open scoped SimultaneousTransfer.PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace
universe u

private theorem trace_eq {A : Type u} [Group A] [TopologicalSpace A] [IsTopologicalGroup A]
    [MeasurableSpace A] [BorelSpace A] [SecondCountableTopology A]
    {dg : Measure A} (p : A) (f : A → ℂ) (θ : A ≃* A)
    (m : OrbitMeasure dg ((TwistedSpace.ofAut θ).centralizer p)) :
    twistedOrbitalIntegral θ p m 1 f = TraceFormula.twistedOrbitalIntegral θ p m.ν f := by
  unfold twistedOrbitalIntegral orbital TraceFormula.twistedOrbitalIntegral
  apply integral_congr_ae
  filter_upwards with q
  have hk : (TwistedSpace.ofAut θ).centralizer p ≤ (1 : A →* ℂˣ).ker := by
    intro x _
    rfl
  rw [weightedOrbit, dite_eq_left hk]
  induction q using Quotient.inductionOn with
  | _ x =>
    change (1 : ℂ) * f (x⁻¹ * p * θ x) = f (x⁻¹ * p * θ x)
    rw [one_mul]

private theorem self_finite {A : Type u} [Group A] (Z : Subgroup A) :
    Finite (LeftQuotient (Z.subgroupOf Z)) := by
  apply Finite.of_surjective (fun _ : Unit => (Quotient.mk _ (1 : Z) : LeftQuotient (Z.subgroupOf Z)))
  intro q
  induction q using Quotient.inductionOn with
  | _ x =>
    refine ⟨(), Quotient.sound (QuotientGroup.rightRel_apply.mpr ?_)⟩
    simp

private theorem full_proper {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] [CharZero F] {G : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine G.X.left] [IsAffineHom G.X.hom] [LocallyOfFiniteType G.X.hom]
    {α : G ≅ G} (D : Source α) (p : Regular α) :
    IsProperMap (cosetOrbit (rationalTwist α) p.val le_rfl) := by
  have closed : GeometricClassClosedStatement.{u} :=
    geometricClassClosed_of_twistedClassZariskiClosed twistedClassZariskiClosed
  exact TwistedSpace.isProperMap_cosetOrbit_of_isClosed (rationalTwist α)
    (rationalTwist_isTopological α) p.val le_rfl (self_finite _)
    (isClosed_range_conj_of_geometricClass α p.val
      (closed G D.reductive α D.finiteOrder p.val (D.model p).semisimple)
      (fun z => rationalClassOpen G D.reductive α z))

/-- Trace formula comparison, convergence and invariance of the unnormalized sums. -/
theorem orbitalComparison : OrbitalStatement.{u} := by
  refine ⟨?_, ?_, ?_⟩
  · intro A _ _ _ _ _ _ dg _ p f
    exact ⟨trace_eq p f, trace_eq p f (MulEquiv.refl A)⟩
  · intro F _ _ _ _ _ G _ _ _ α D
    refine ⟨D.convergence semisimpleOrbitProper weightedIntegrable, ?_⟩
    intro p f
    have hc := centralizerIndex (rationalTwist α) (rationalTwist_isTopological α) p.val _ (D.le p)
      (fun _ hz _ ha => (D.model p).commute hz (D.le p ha))
      D.dg (D.neutral p) (D.full p) ⟨D.components p⟩
    have ho := hc.2 D.ω D.continuous f (SchwartzBruhat.continuous f)
    exact ⟨weightedIntegrable _ _ _ le_rfl (full_proper D p) D.dg (D.full p)
      D.ω D.continuous f, ho.2, ho.1⟩
  · intro F _ _ _ _ _ H J _ _ _ _ _ β φ E S
    have h := stableConvergence semisimpleOrbitProper orbitIntegrable H J β φ E S
    refine ⟨h, ?_⟩
    intro coh p q R T c hpq f
    rw [stableOrbitalIntegral, stableOrbitalIntegral, Finset.mul_sum]
    refine R.sum_translate T E c hpq _ _ ?_
    intro t r x hx
    have he : E.includeCenter c * S.action.act (E.project x) r.val = t.val := by
      rw [S.action.lifted, hx]
    have hk : E.project (E.includeCenter c) = 1 := by
      apply MonoidHom.mem_ker.mp
      rw [S.action.kernel]
      exact ⟨c, rfl⟩
    have hd : sqrtDiscriminant β (E.project t.val) = sqrtDiscriminant β (E.project r.val) := by
      rw [← he, map_mul, hk, one_mul, S.action.projects, sqrtDiscriminant_conj]
    have hm := LinearMap.congr_fun (S.normalized_translate coh h r t c (E.project x) he) f
    change sqrtDiscriminant β (E.project t.val) * auxiliaryOrbital S t f =
      ((S.χ c)⁻¹ : ℂˣ).val * (sqrtDiscriminant β (E.project r.val) * auxiliaryOrbital S r f) at hm
    rw [hd, mul_left_comm ((S.χ c)⁻¹ : ℂˣ).val] at hm
    exact mul_left_cancel₀ (E.discriminant_ne_zero r) hm

end Langlands.Endoscopy.Transfer

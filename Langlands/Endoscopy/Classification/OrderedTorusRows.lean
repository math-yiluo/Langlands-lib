import Langlands.Endoscopy.Classification.PacketMatching
import Langlands.Endoscopy.Classification.OrderedUnitMatchProof
import Langlands.Endoscopy.SimultaneousTransfer.MatchingSum
import Langlands.Endoscopy.SimultaneousTransfer.OrbitalCharacter
import Langlands.Endoscopy.SimultaneousTransfer.CentralizerIndex

/-! # The two torus orbits in the ordered row -/

noncomputable section
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj MatrixGroups
namespace Langlands.Endoscopy.Classification.PacketTable.Orbital
open Langlands.GroupScheme HarmonicAnalysis SimultaneousTransfer Packet PrincipalCuts
open EllipticSL2
open scoped PointInstances

universe u v w i g r o a
set_option autoImplicit false
set_option maxHeartbeats 1600000

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F]

/-- Compare each of the two full orbital integrals separately, keeping the
discriminant with the coefficient when passing to the explicit torus formula. -/
theorem Ordered.equations_of_torus {L P M : LocalGroup.{g}} (O : Ordered F L P M)
    {d : F} [Fact (¬ IsSquare d)] {c : Fˣ} (m : RegularMeasures d c)
    (v : AbsoluteValue F ℝ) (Λ : ℂ) (t : Fˣ)
    (α : SL(2, F) → L.X) (β : Torus d → M.X)
    (z : O.m.N.rows O.m.E → Torus d) (hz : ∀ δ, (z δ).val.val.im ≠ 0)
    (e : ∀ δ, ↥(O.m.reps δ).reps ≃ Bool)
    (hstable : ∀ δ (p : SchwartzBruhat P.X) (n : SchwartzBruhat M.X),
      (O.m.S.tests O.m.conv).orbital δ.val (Rational.test O.m.ordinary (O.target p n)) =
        p 1 * n (β (z δ)))
    (hfactor : ∀ δ (q : ↥(O.m.reps δ).reps),
      O.m.N.twistRoot * O.m.N.extend O.m.E O.m.A.Δ δ.val q.val.val *
        sqrtDiscriminant O.m.X.α q.val.val =
      normWeight d (t : F) * factor v Λ (z δ) (orbitRep (z δ) c (e δ q)))
    (horbit : ∀ δ (q : ↥(O.m.reps δ).reps) (f : SchwartzBruhat L.X),
      orbital (rationalTwist O.m.X.α) q.val.val le_rfl (O.m.X.D.full q.val)
        O.m.X.D.ω (O.source f) =
      orbitValue (m (z δ) (hz δ)) (fun y => f (α y)) (e δ q))
    (f : SchwartzBruhat L.X) (p : SchwartzBruhat P.X) (n : SchwartzBruhat M.X)
    (h : EllipticSL2.Transfers (fun y => f (α y)) v Λ t m (fun y => p 1 * n (β y))) :
    O.m.Equations (O.source f) (O.target p n) := by
  intro δ
  have row := (matchingSum orbitalCharacter centralizerIndex _ _ _ _ _ _ _ _ _ _ O.m.A
    O.m.measures O.m.X.d O.m.conv O.m.reps δ (O.source f)).2.2
  refine (hstable δ p n).trans ((h (z δ) (hz δ)).trans (Eq.trans ?_ row.symm))
  rw [orbitSum, ← Equiv.sum_comp (e δ)]
  conv_rhs => rw [← Finset.sum_attach]
  rw [Finset.mul_sum, Finset.mul_sum]
  refine Finset.sum_congr rfl fun q _ => ?_
  rw [Source.fullIntegral, horbit, ← mul_assoc, ← hfactor]
  simp only [mul_assoc]

end Langlands.Endoscopy.Classification.PacketTable.Orbital

import Langlands.Endoscopy.GlobalPacket.Exhaustion.EllipticSupport
import Langlands.Endoscopy.GlobalPacket.Exhaustion.DiscreteRange

/-! # Proper inducing support in the arithmetic range -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 5400
set_option maxHeartbeats 3200000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
universe u

/-- A selected proper class has a positive GL part and a residual summand
whose unpaired blocks fit the target. The residual sum can itself contain pairs. -/
def ResidualInducing {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E} {T : Target F n E c} {C : CuspidalData.{u}}
    (S : Source T C) (G : HeckeSimple F E C n)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {L : Finset (FinitePlace F)} (J : HeckeJoint G.X L) : Prop :=
  ∀ t a, ¬ H.EmptyProper J (J.fibre (G.T.transfer.val ∘ classOf) t a) →
    ∃ s r, G.P.LeviBlocks t a s r ∧ ∃ (b : Finset (Block (FixedClass c))) (v : FormalSum C.Class),
      T.Fits S.seed b ∧ r = b.val.map S.j.block + (v + dual C v)

/-- Nonempty proper selection fixes both the arithmetic branch and the radius.
In every other case the proper remainder vanishes at every test of the level. -/
def ResidualSupportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E} {T : Target F n E c} {C : CuspidalData.{u}}
    (S : Source T C) (G : HeckeSimple F E C n)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {L : Finset (FinitePlace F)} (J : HeckeJoint G.X L)
    (R : HeckeRanks F E C), R.Below n → G.P.Separates → G.P.Rigid →
    H.Inducing G.P R J G.T.transfer.val → ResidualInducing S G H J →
    ∀ (ψ : LinearParameters C n) (t : ℝ),
      let W := J.fibre (G.T.transfer.val ∘ classOf) t (G.P.c ψ)
      (¬ H.EmptyProper J W → S.Proper ψ ∧ t = G.P.t ψ) ∧
      (¬ S.Proper ψ ∨ t ≠ G.P.t ψ → H.EmptyProper J W ∧ ∀ f : G.X.Level L, H.remainder J W f = 0)

end Langlands.Endoscopy.GlobalPacket.Exhaustion

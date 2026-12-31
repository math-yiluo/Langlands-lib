import Langlands.Endoscopy.GlobalPacket.Exhaustion.ResidualSupport
import Langlands.Stabilization.Global.HeckeExhaustion

/-! # Lower discrete support and arithmetic transport in Levi induction -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 5800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Endoscopy.Parameter Langlands.Endoscopy.Parameter.GlobalGL
open Langlands.Stabilization.Global Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
universe u

/-- The lower group has zero closed fibres outside its own admissible range.
The relabelling of any fitting lower block set gives fitting residual blocks. -/
def LowerTransport {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E}
    {T : Target F n E c} {C : CuspidalData.{u}} (S : Source T C)
    {R : HeckeRanks F E C} (L : HeckeLower R n) : Prop :=
  ∃ (c' : E ≃+* E) (T' : Target F L.n E c') (S' : Source T' C),
    (∀ ξ, ¬ S'.Admissible ξ → L.G.inside ξ = ⊥) ∧
    ∀ (s : Blocks c') (hd : degree s.sum = L.n), T'.Fits S'.seed s.support →
      ∃ b : Finset (Block (FixedClass c)), T.Fits S.seed b ∧
        L.τ.act (S'.j.parameter s hd).val.val = b.val.map S.j.block

/-- Refine the inducing rule on the actual selected spaces. Only the residual
site chosen in that rule needs to respect the arithmetic transport. -/
def LowerInducing {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E}
    {T : Target F n E c} {C : CuspidalData.{u}} (S : Source T C)
    (G : HeckeSimple F E C n) (R : HeckeRanks F E C)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {V : Finset (FinitePlace F)} (J : HeckeJoint G.X V) : Prop :=
  ∀ (a : J.pairs) (j : H.family.Pair),
    ∀ b ∈ (selected (J.label a) G.X.U.K V H.B (H.terms V)).selected j.1,
    ∃ s : FormalSum C.Class, 0 < GlobalGL.degree s ∧
      let reads := fun r => G.P.Reads (J.radius a) (G.T.transfer.val (classOf (J.family a)))
        (fun k => G.P.arch s k + G.P.arch (dual C s) k + G.P.arch r k)
        (fun w => G.P.poly s w * G.P.poly (dual C s) w * G.P.poly r w)
      (2 * GlobalGL.degree s = n ∧ reads 0 ∧ T.Fits S.seed ∅) ∨
      ∃ L : HeckeLower R n, 2 * GlobalGL.degree s + L.n = n ∧ L.Selected ∧
        (∀ r ∈ L.summands, reads r) ∧ LowerTransport S L

/-- Lower discrete exclusion determines the admissible lower label of a
nonempty selected set. Use it to recover the two induction hypotheses. -/
def LowerInductionStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {n : ℕ} {c : E ≃+* E}
    {T : Target F n E c} {C : CuspidalData.{u}} (S : Source T C)
    (G : HeckeSimple F E C n) (R : HeckeRanks F E C)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {V : Finset (FinitePlace F)} (J : HeckeJoint G.X V), R.Below n →
    (∀ L : HeckeLower R n, L.Selected →
      ∃ ξ, L.G.P.t ξ = L.t ∧ L.G.P.c ξ = L.c ∧ L.G.inside ξ ≠ ⊥) ∧
    (LowerInducing S G R H J → H.Inducing G.P R J G.T.transfer.val ∧ ResidualInducing S G H J)

end Langlands.Endoscopy.GlobalPacket.Exhaustion

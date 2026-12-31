import Langlands.Endoscopy.GlobalPacket.Exhaustion.LowerInduction
import Langlands.Endoscopy.GlobalPacket.Exhaustion.CountedAssembly

/-! # Transport of residual blocks from a smaller counted comparison -/

noncomputable section
set_option autoImplicit false
set_option maxRecDepth 6200
set_option maxHeartbeats 5800000
open CategoryTheory AlgebraicGeometry MeasureTheory
open scoped CategoryTheory.MonObj Classical
open Langlands.Global Langlands.Automorphic Langlands.Endoscopy.Parameter
open Langlands.Endoscopy.Parameter.GlobalGL Langlands.Stabilization.Global
open Langlands.Stabilization.Global.HeckeSpectrum
open Langlands.TraceFormula.TwistedDiscrete.ProperLevi

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet
universe u v r w m n q

/-- The two tests which can affect an unchanged residual block set.
There are no nonempty block sets of degree zero. -/
def Target.AgreesBelow {F : Type} [Field F] [NumberField F] {E : Type} [Field E]
    [NumberField E] [Algebra F E] {N k : ℕ} {c : E ≃+* E}
    (T : Target F N E c) (T' : Target F k E c) : Prop :=
  T.determinant = T'.determinant ∧ (0 < k → T.parity = T'.parity)

/-- Check the tests in each series, characterize the empty residual branch
and obtain lower transport on the actual closed fibres. -/
def ResidualTransportStatement : Prop :=
  ∀ {F : Type} [Field F] [NumberField F] {N : ℕ},
  (∀ {k : ℕ} (h : Even N) (h' : Even k),
    (Target.oddSO (F := F) h).AgreesBelow (.oddSO h')) ∧
  (∀ {k : ℕ} (h : Odd N) (h' : Odd k) (χ : HeckeCharacter F) (e : χ ^ 2 = 1),
    (Target.sp h χ e).AgreesBelow (.sp h' χ e)) ∧
  (∀ {k : ℕ} (h : Even N) (h' : Even k) (χ : HeckeCharacter F) (e : χ ^ 2 = 1)
      (p : N = 2 → χ ≠ 1) (p' : k = 2 → χ ≠ 1),
    (Target.evenSO h χ e p).AgreesBelow (.evenSO h' χ e p')) ∧
  ∀ {E : Type} [Field E] [NumberField E] [Algebra F E],
  (∀ {k : ℕ} (d : Unitary.Datum F E) (a : ℕ), 2 * a + k = N →
    (Target.mok (N := N) d).AgreesBelow (.mok (N := k) d)) ∧
  ∀ [CompactSpace (AdeleQuotient E)] {c : E ≃+* E} {T : Target F N E c}
    {C : CuspidalData.{u}} (S : Source T C),
  (T.Fits S.seed ∅ ↔ ∀ χ, T.determinant = some χ → χ = 1) ∧
  ∀ {R : HeckeRanks F E C} (L : HeckeLower R N) {T' : Target F L.n E c} (S' : Source T' C),
    T.AgreesBelow T' → S.seed = S'.seed →
    (∀ k ν, L.τ.map k (S'.j.incl k ν) = S.j.incl k ν) →
    ∀ (M : LinearParameters C L.n → LocalPacket.{v,w+1,r,0,0,w} L.G.X)
      {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
      [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi L.G.X A κ)
      [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
      (I : ℝ → L.G.X.D.space →ₗ[ℂ] ℂ) {J : Type} (Y : HeckeSystem L.G.X J)
      (rows : LinearParameters C L.n → Y.Classes) (D₀ : HeckeDiscrete L.G.X)
      (π : ∀ ψ, (M ψ).Actions L.G.σ),
      (∀ ψ, L.G.inside ψ = ({ L.G with D := D₀ } : HeckeSimple F E C L.n).inside ψ) →
      CountedConclusion.{u,v,r,w,m,n,q} S' L.G M H I Y rows D₀ π → LowerTransport S L

end Langlands.Endoscopy.GlobalPacket.Exhaustion

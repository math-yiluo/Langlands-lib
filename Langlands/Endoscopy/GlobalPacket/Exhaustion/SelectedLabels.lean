import Langlands.Endoscopy.GlobalPacket.Exhaustion.ResidualTransport
import Langlands.Stabilization.Global.HeckeBlockTransfer
import Langlands.Stabilization.Global.HeckeBlockRadius

/-! # Selected Levi labels with a counted residual spectrum -/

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

open Langlands.TraceFormula.TwistedDiscrete.NormalizedDiscrete

namespace Langlands.Endoscopy.GlobalPacket.Exhaustion
open Packet HeckeBlockRadius HeckeBlockTransfer
universe u v r w m n q

/-- Counted comparison at the particular lower site used by the residual
block. Relabelling acts on the same lower cuspidal embedding. -/
def CountedResidual {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{u}} (S : Source T C)
    {R : HeckeRanks F E C} (L : HeckeLower R N) : Prop :=
  ∃ (T' : Target F L.n E c) (S' : Source T' C), T.AgreesBelow T' ∧ S.seed = S'.seed ∧
    (∀ k ν, L.τ.map k (S'.j.incl k ν) = S.j.incl k ν) ∧
    ∃ (M : LinearParameters C L.n → LocalPacket.{v,w+1,r,0,0,w} L.G.X)
      (A : Type) (_ : NormedAddCommGroup A) (_ : InnerProductSpace ℝ A) (_ : FiniteDimensional ℝ A)
      (_ : MeasurableSpace A) (_ : BorelSpace A) (κ : Type) (H : HeckeLevi L.G.X A κ)
      (_ : Fintype κ) (reg : ∀ l, Fintype (RegularClass (H.family.levi l)))
      (I : ℝ → L.G.X.D.space →ₗ[ℂ] ℂ) (J : Type) (Y : HeckeSystem L.G.X J)
      (rows : LinearParameters C L.n → Y.Classes) (D₀ : HeckeDiscrete L.G.X)
      (π : ∀ ψ, (M ψ).Actions L.G.σ),
      (∀ ψ, L.G.inside ψ = ({ L.G with D := D₀ } : HeckeSimple F E C L.n).inside ψ) ∧
      CountedConclusion.{u,v,r,w,m,n,q} S' L.G M H (_regular := reg) I Y rows D₀ π

/-- Block polynomials and squared radii attached to nonempty selected
inducing spaces. The first branch has no residual classical factor. -/
def SelectedLabels {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{u}} (S : Source T C)
    (G : HeckeSimple F E C N) (R : HeckeRanks F E C)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {V : Finset (FinitePlace F)} (J : HeckeJoint G.X V) : Prop :=
  ∀ (a : J.pairs) (j : H.family.Pair),
    ((selected (J.label a) G.X.U.K V H.B (H.terms V)).selected j.1).Nonempty →
    let t := J.radius a
    let y := G.T.transfer.val (classOf (J.family a))
    ∃ (s : FormalSum C.Class) (p : Polys F E) (e : Exchange G.P),
      0 < GlobalGL.degree s ∧ Describes G.P s p ∧
      ((2 * GlobalGL.degree s = N ∧ t ^ 2 = 2 * square G.P s ∧
        Represents G.P y (p * e.opposite p) ∧ (∀ χ, T.determinant = some χ → χ = 1)) ∨
      ∃ (L : HeckeLower R N) (τ : Twist G.P L), 2 * GlobalGL.degree s + L.n = N ∧
        L.Selected ∧ Compatible G.P L ∧ t ^ 2 = 2 * square G.P s + L.t ^ 2 ∧
        Represents G.P y (p * e.opposite p * τ.output) ∧ CountedResidual.{u,v,r,w,m,n,q} S L)

/-- The same selected labels give the ordinary and arithmetic inducing
rules needed by the site comparison and the grouped trace result. -/
def SelectedLabelsStatement : Prop :=
  ResidualTransportStatement.{u,v,r,w,m,n,q} → LowerInductionStatement.{u} →
  ∀ {F : Type} [Field F] [NumberField F] {E : Type} [Field E] [NumberField E]
    [Algebra F E] [CompactSpace (AdeleQuotient E)] {N : ℕ} {c : E ≃+* E}
    {T : Target F N E c} {C : CuspidalData.{u}} (S : Source T C)
    (G : HeckeSimple F E C N) (R : HeckeRanks F E C)
    {A : Type} [NormedAddCommGroup A] [InnerProductSpace ℝ A] [FiniteDimensional ℝ A]
    [MeasurableSpace A] [BorelSpace A] {κ : Type} (H : HeckeLevi G.X A κ)
    [Fintype κ] [_regular : ∀ l, Fintype (RegularClass (H.family.levi l))]
    {V : Finset (FinitePlace F)} (J : HeckeJoint G.X V), R.Below N →
    Opposite G.P → SelectedLabels.{u,v,r,w,m,n,q} S G R H J →
      LowerInducing S G R H J ∧ H.Inducing G.P R J G.T.transfer.val ∧ ResidualInducing S G H J

end Langlands.Endoscopy.GlobalPacket.Exhaustion

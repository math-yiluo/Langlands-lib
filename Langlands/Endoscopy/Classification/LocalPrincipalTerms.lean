import Langlands.Endoscopy.Classification.LocalAubertInput
import Langlands.Endoscopy.Classification.LocalAubertTransfer
import Langlands.Endoscopy.SimultaneousTransfer.ParabolicIntegral
import Langlands.Endoscopy.Tempered.CosetRestrictionStatement
import Langlands.Representation.Aubert.General.Parabolic
import Langlands.Representation.Smooth.Transfer.PullbackProof

/-! # Parabolic terms and matching tests in the principal Aubert comparison -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open MeasureTheory HarmonicAnalysis SimultaneousTransfer TwistedAubert
open Aubert Aubert.General Aubert.ActualCutComplex BaseChange
open scoped Classical
universe u v w i g r o a b d

namespace PrincipalCuts

/-- One rational orbital integral, in coordinates with a specified twist. -/
structure Orbit (A : LocalGroup.{g}) (θ : MulAut A.X) where
  [second : SecondCountableTopology A.X]
  point : A.X
  measure : OrbitMeasure A.haar ((TwistedSpace.ofAut θ).centralizer point)
  discriminant : ℝ
  positive : 0 < discriminant
  integrable : ∀ f : SchwartzBruhat A.X,
    Integrable (weightedOrbit (TwistedSpace.ofAut θ) point le_rfl 1 f) measure.ν

def Orbit.value {A : LocalGroup.{g}} {θ : MulAut A.X} (R : Orbit A θ)
    (f : SchwartzBruhat A.X) : ℂ :=
  letI := R.second
  R.discriminant * orbital (TwistedSpace.ofAut θ) R.point le_rfl R.measure 1 f

/-- A stable sum and the corresponding finite sum on the twisted space.
The scalar on each source orbit includes the transfer factor. -/
structure Row (A : LocalGroup.{b}) (B : LocalGroup.{g}) (θ : MulAut A.X) where
  source : Finset (Orbit A θ)
  target : Finset (Orbit B 1)
  nonempty : target.Nonempty
  factor : Orbit A θ → ℂˣ

def Row.Matches {A : LocalGroup.{b}} {B : LocalGroup.{g}} {θ : MulAut A.X} (R : Row A B θ)
    (f : SchwartzBruhat A.X) (t : SchwartzBruhat B.X) : Prop :=
  (∑ y ∈ R.target, y.value t) = ∑ x ∈ R.source, (R.factor x : ℂ) * x.value f

/-- A normalized constant term for the trivial twisting character. -/
structure Descent (A : LocalGroup.{g}) (θ : MulAut A.X) (M : LocalGroup.{b}) (τ : MulAut M.X) where
  chart : ParabolicChart (TwistedSpace.ofAut θ) (TwistedSpace.ofAut τ)
  inclusion : ∀ m, chart.j m = chart.i m
  measures : chart.Iwasawa A.haar M.haar
  constant : SchwartzBruhat A.X →ₗ[ℂ] SchwartzBruhat M.X
  formula : ∀ f m, constant f m = chart.constant 1 f m

/-- Use the whole open identity subgroup and the restriction of the full measure. -/
def connected (L : LocalGroup.{g}) : LocalGroup.{g} where
  X := L.identity.toSubgroup
  lc := L.identity.isOpen.locallyCompactSpace
  haar := L.haar.comap ((↑) : L.identity.toSubgroup → L.X)
  isHaar := isHaarMeasure_comap_subtypeVal _ L.identity.isOpen L.haar
  identity := ⊤

def restrict (L : LocalGroup.{g}) : SchwartzBruhat L.X →ₗ[ℂ] SchwartzBruhat (connected L).X :=
  SchwartzBruhat.restrictClosed (L.identity.toSubgroup.isClosed_of_isOpen L.identity.isOpen)

def restriction (L : LocalGroup.{g}) (π : LocalGroup.Irr.{g,r} L) :
    SmoothRep.{0,g,r} ℂ (connected L).X :=
  SmoothRep.of ((L.model π).representation.comp L.identity.toSubgroup.subtype)
    (isSmooth_comp _ continuous_subtype_val (L.model π).isSmooth)

/-- An ordinary Levi on the connected subgroup with its parabolic decomposition,
normalized functors and measures. -/
structure Ordinary (L : LocalGroup.{g}) where
  [na : NonarchimedeanGroup (connected L).X]
  P : Subgroup (connected L).X
  M : Subgroup (connected L).X
  U : Subgroup (connected L).X
  h : IsSemidirectDecomposition P M U
  closed : IsClosed (U : Set (connected L).X)
  closedM : IsClosed (M : Set (connected L).X)
  μ : Measure M
  [haar : μ.IsHaarMeasure]
  adm : ∀ π : LocalGroup.Irr.{g,r} L,
    IsAdmissible ((jacquetFunctor h closed).obj (restriction L π)).representation
  indAdm : ∀ π : LocalGroup.Irr.{g,r} L,
    IsAdmissible ((normalizedInductionFunctor h closed).obj
      ((jacquetFunctor h closed).obj (restriction L π))).representation

namespace Ordinary
variable {L : LocalGroup.{g}} (P : Ordinary.{g,r} L)

def levi : LocalGroup.{g} where
  X := P.M
  lc := P.closedM.locallyCompactSpace
  haar := P.μ
  isHaar := P.haar
  identity := ⊤

/-- Each occurrence uses the whole restricted representation, even when reducible. -/
def jac (π : LocalGroup.Irr.{g,r} L) : Distribution P.levi.X :=
  letI := P.na
  letI := P.haar
  letI := P.closedM.locallyCompactSpace
  Character.distribution (G := ↥P.M) P.μ _ (P.adm π)

def term (π : LocalGroup.Irr.{g,r} L) : Distribution (connected L).X :=
  letI := P.na
  Character.distribution (connected L).haar _ (P.indAdm π)

structure Constant where
  data : Descent (connected L) 1 P.levi 1
  diagonal : ∀ m : P.M, data.chart.i m = m.val
  radical : data.chart.U = P.U

end Ordinary
end PrincipalCuts

namespace PacketTable.GLComparison
open PrincipalCuts AubertFamily
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {x : Key K} {z : B.Swap x} {p : ℕ} [Fact p.Prime] {E : PadicField.{b} p}
    {H : E.TopologicalData} (Y : GLComparison.{u,v,w,i,g,r,o,a,b,d} D z H)

/-- The diagonal block of the unsigned operator on Jacquet modules. -/
def jacquetOperator (s : Cuts x.G.degree) :
    Module.End ℂ ((Aubert.ActualCutComplex.shape s).JacquetModule (action H Y.X.A)) :=
  (coefficient H Y.X.θ Y.X.A Y.X.T Y.X.ht Y.X.m s).toLinearMap ∘ₗ
    LinearMap.proj (reflect s) ∘ₗ
    LinearMap.single ℂ (fun t : Cuts x.G.degree => (Aubert.ActualCutComplex.shape t).JacquetModule (action H Y.X.A)) s

/-- The actual block Levi and normalized constant term in the target coordinates. -/
structure CutLevi (s : Cuts x.G.degree) where
  M : LocalGroup.{b}
  e : letI := H.topology; M.X ≃ₜ* (Aubert.ActualCutComplex.shape s).Levi E.Carrier
  τ : MulAut M.X
  data : Descent (D.gl x).glGroup (D.gl x).twist M τ
  diagonal : ∀ m, data.chart.i m = Y.target ((Aubert.ActualCutComplex.shape s).leviEmbedding E.Carrier (e m))
  radical : ∀ u, Y.target u ∈ data.chart.U ↔ u ∈ (Aubert.ActualCutComplex.shape s).unipotentSubgroup E.Carrier
  adm : IsAdmissible ((H.normalizedJacquet (Aubert.ActualCutComplex.shape s) (action H Y.X.A)).comp e.toMonoidHom)

variable {Y} {s : Cuts x.G.degree}

def CutLevi.jac (P : Y.CutLevi s) : Distribution P.M.X :=
  twistedDistribution P.M.haar _ P.adm (Y.jacquetOperator s)

end PacketTable.GLComparison
end Langlands.Endoscopy.Classification

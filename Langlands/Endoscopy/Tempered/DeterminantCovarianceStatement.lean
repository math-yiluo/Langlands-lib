import Langlands.Endoscopy.Tempered.WeylTwistStatement
import Langlands.Endoscopy.Tempered.InducedDeterminantStatement
import Langlands.Endoscopy.Tempered.ExtensionDeterminantStatement
import Langlands.Endoscopy.Tempered.ReflectionSignStatement

/-! # Covariance of paired operators on elementary generators -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification PacketTable Packet ClassicalTits InducedLabels
open scoped Classical

universe u v w i g r o a f l

namespace InducedLabels
variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x)

/-- At a good reflection use a single quotient measure, deformation and
normalization for every residual class. -/
def ReflectionIntegral (χ : (B.group x).X →* ℂˣ) (j : Fin q.t) : Prop :=
  let w := (q.reflGen j).2
  ∃ A : WeylKernel (R.lift q w).rep, A.N' ≤ χ.ker ∧
    ∀ c : q.Class, A.Realizes (R.model q).half
      ((R.linear.inducing q c).comp (R.model q).project)
      (fun f => (R.normalized q w c f).val.val)

/-- A representative or its inverse reads as the reflection in the displayed
block, up to a factor from the identity component. -/
def ReflectionChart : Prop :=
  ∃ (F : Type f) (_ : Field F) (_ : CharZero F) (L : Type l) (_ : Field L)
    (_ : CharZero L) (_ : Algebra F L) (m : ℕ) (d : Fˣ) (b : L)
    (hb : b ^ 2 = algebraMap F L d) (e : (B.group x).X ≃* Even.fullPoints m d),
    (∀ t, t ∈ (B.group x).identity ↔ e t ∈ Even.special m d) ∧
    ∀ j, B.C.goodType (B.P x).group (q.gl j) →
      ∃ s : Signed (m + 1), OneReflectedBlock (B.C.dim (q.gl j)) s ∧
        ∃ y : (B.group x).X, y ∈ (B.group x).identity ∧
          let h := (R.lift q (q.reflGen j).2).rep
          ((Even.fullFrame m d b hb).read (e (y * h)) = matrix .even L s ∨
            (Even.fullFrame m d b hb).read (e (y * h⁻¹)) = matrix .even L s)

/-- Only the residual generators and the good reflections require product
comparisons. The split zero residual group has its own endpoint rule. -/
def GeneratorMatching (F : R.LeviFactors q) (Y : R.linear.Twists q) : Prop :=
  q.residual.G ≠ Index.splitEven 0 →
    (∀ k : (B.P q.residual).I, ∃ ε,
      ResidualComponent B q.residual (Packet.e k) ε ∧
      Nonempty (CoTempered.LeviProduct.Matching F 1 (Packet.e k) ε Y)) ∧
    ∀ j, B.C.goodType (B.P x).group (q.gl j) → ∃ ε,
      ResidualComponent B q.residual 0 ε ∧
      Nonempty (CoTempered.LeviProduct.Matching F (q.reflGen j).2 0 ε Y)

end InducedLabels

/-- Construct the twist of the full induced representations together with
the sign on each generator of the packet quotient. -/
def DeterminantCovarianceStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    (R : D.Operators) {x : Key K} (q : B.Presentation x) (F : R.LeviFactors q)
    (Y : R.linear.Twists q) (hz : (B.P x).family.det (z _) = 0)
    (χ : (B.group x).X →* ℂˣ),
    let y := q.residual
    0 < q.t → B.Presents x → x.G.Tempered x.ψ → B.Presents y →
    B.C.kind (B.P y).group = .evenO → (B.packet y).MultiplicityFree →
    (∀ b : Key K, b.G = y.G → b.G.Smaller x.G → b.G.Tempered b.ψ → D.ECR2 b) →
    R.SignedLifts q Y → (∀ j, Function.Involutive (Y.θ (q.gl j))) →
    (y.G = Index.splitEven 0 → B.TrivialEndpoint) →
    (y.G ≠ Index.splitEven 0 → ResidualComponent B y 0 1) →
    (∀ t, (χ t : ℂ) = if t ∈ (B.group x).identity then 1 else -1) →
    (∀ t : (R.model q).P, (χ t.val : ℂ) =
      if ((R.model q).project t).2 ∈ (B.group y).identity then 1 else -1) →
    GeneratorMatching R q F Y → (∀ c, R.NormalizedUnit q c) →
    ReflectionChart.{u,v,w,i,g,r,o,a,f,l} R q →
    (∀ j, B.C.goodType (B.P x).group (q.gl j) → ReflectionIntegral R q χ j) →
    DeterminantTransport R q χ hz

end Langlands.Endoscopy.Tempered

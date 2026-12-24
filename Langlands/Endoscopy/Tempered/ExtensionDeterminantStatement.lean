import Langlands.Endoscopy.CoTempered.LeviProduct
import Langlands.Endoscopy.Classification.LocalIndex
import Langlands.Endoscopy.Classification.ProperInduction

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable Packet
open scoped Classical TensorProduct

universe u v w i g r o a

set_option maxHeartbeats 1400000 in
/-- One equivalence of inducing spaces for the determinant twist, compatible with
all matched paired extensions. At split O(0) it can be taken to be the identity. -/
def ExtensionDeterminantStatement : Prop :=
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
    (∀ t : (R.model q).P, (χ t.val : ℂ) =
      if ((R.model q).project t).2 ∈ (B.group y).identity then 1 else -1) →
    (∀ s : A (B.P y).I, (B.P x).family.evenDet hz
        (q.blockInclusion.inclusion ((B.P y).family.centralRelations.mkQ s)) =
      (B.P y).family.det s) ∧
    ∀ c : q.Class, ∃ (d : q.Class)
      (e : (R.linear.tensor q ⊗[ℂ] (B.group y).model c.val) ≃ₗ[ℂ]
        (R.linear.tensor q ⊗[ℂ] (B.group y).model d.val)),
      (∀ (t : (R.model q).P) v,
        (χ t.val : ℂ) • e (R.linear.inducing q c ((R.model q).project t) v) =
          R.linear.inducing q d ((R.model q).project t) (e v)) ∧
      ∀ (w : q.Weyl) (s : A (B.P y).I),
        (y.G ≠ Index.splitEven 0 → ∃ ε, ResidualComponent B y s ε ∧
          Nonempty (CoTempered.LeviProduct.Matching F w s ε Y)) →
        let a := (B.P y).family.centralRelations.mkQ s
        ∀ v, (R.extension q w a d).toLinearEquiv (e v) =
          parityCharacter ((B.P y).family.det s) • e ((R.extension q w a c).toLinearEquiv v)

end Langlands.Endoscopy.Tempered

import Langlands.Endoscopy.Tempered.SignedOuterNormalizationStatement
import Langlands.Endoscopy.Tempered.InducedWhittakerStatement
import Langlands.Endoscopy.Tempered.OuterRemovalStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker
open scoped Classical

universe u v w i g r o a

set_option maxHeartbeats 2000000 in
/-- Outer data for the signed table from heredity, Levi normalization and
exceptional Jacquet equations for nonzero inducing functionals. -/
def SignedOuterDataStatement : Prop :=
  ∀ (X : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (X.B.group X.x).X]
    [NonarchimedeanGroup X.H]
    (δ : (X.B.group X.x).X) (U : Subgroup (X.B.group X.x).X) (χ : U →* ℂˣ),
    let s := X.p.component X.z + (X.B.P X.x).sArthur
    X.B.C.kind (X.B.P X.x).group = .evenO → s ∉ (X.B.P X.x).family.plus →
    (∃ k, Nonempty (X.R.Splitting X.p k)) →
    δ ∉ X.H → δ ^ 2 = 1 → U ≤ X.H → Outer.Preserves δ U χ →
    DetectsOuterGeneric X.B X.x X.D s δ U χ →
    (∀ j, Outer.AtMostOne U χ (packetRep X.B X.x j)) →
    ∀ (A : Subgroup (linearGroup X)) (α : A →* ℂˣ)
      (B : Subgroup (X.B.group X.p.residual).X) (β : B →* ℂˣ),
    Module.finrank ℂ (functionals A α (linearPart X)) = 1 →
    (∀ b, Outer.AtMostOne B β (residualPart X b)) → Branch X U χ A α B β →
    let R := X.R
    let p := X.p
    let z := X.z
    ∀ (Y : R.linear.Twists p) (F : R.LeviFactors p),
    0 < p.t → p.residual.G.Tempered p.residual.ψ → (X.B.P p.residual).sArthur = 0 →
    (∀ y : Key X.K, y.G = p.residual.G → y.G.Smaller X.x.G → y.G.Tempered y.ψ → X.D.ECR2 y) →
    R.SignedLifts p Y → (∀ j, Function.Involutive (Y.θ (p.gl j))) →
    ∀ (ε₀ : (X.B.group p.residual).X), F.ProductIdentity Y z.toWeyl z.s₀ →
    let D := X.B.packet p.residual
    (∀ j k, D.label j = D.label k → D.pairing j = D.pairing k) →
    ∀ (N : ∀ b, Subgroup (R.linear.points b)) (ψ : ∀ b, N b →* ℂˣ),
    SignedResidualGeneric X.B p.residual X.D z.s₀ ε₀ B β →
    let L := fun b => functionals (N b) (ψ b) (R.linear.factor b).representation
    (∀ j, X.B.C.dim (p.gl j) < X.x.G.degree → Module.finrank ℂ (L (p.gl j)) = 1) →
    (∀ j, X.B.C.dim (p.gl j) < X.x.G.degree → ∀ ℓ : L (p.gl j),
      ℓ.val.comp (Y.T (p.gl j)).toLinearMap = ℓ.val) →
    (∀ j (n : N (p.gl j)), ∃ a : A, a.val = Pi.mulSingle j n.val ∧ α a = ψ _ n) →
    (∀ (c : p.Class) (ω : functionals (A.prod B) (character α β) (R.linear.inducing p c)),
      ω.val ≠ 0 → ∃ (Z : R.GenericRealization p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, ε₀) : (X.B.group X.x).X) * (Z.lift z.toWeyl).rep ∧
        let τ := Z.model.rep (R.linear.inducing p c)
        OuterEquationData X.H U χ δ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar z.toWeyl)) ω.val) →
    X.OuterData

end Langlands.Endoscopy.Tempered

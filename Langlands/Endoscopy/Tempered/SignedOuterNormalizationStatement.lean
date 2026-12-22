import Langlands.Endoscopy.Tempered.SignedLeviWhittakerStatement
import Langlands.Endoscopy.Tempered.TwoCosetDetectionStatement
import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement
import Langlands.Endoscopy.Classification.GenericRealization
import Langlands.Endoscopy.Outer.WhittakerTraceStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open MeasureTheory GenericIntertwining Whittaker
open scoped Classical

universe u v w i g r o a

/-- Analytic and geometric inputs for the exceptional equation of §1.8.
The operator `T` goes to a translated induction, before pairing. -/
def OuterEquationData {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (H U : Subgroup G) (χ : U →* ℂˣ) (δ : G) (P : Parabolic G) (u : Lift P P)
    (τ : Representation ℂ P.M V) (T : (P.ind τ).IntertwiningMap (P.ind (u.act τ)))
    (ω : Module.Dual ℂ V) : Prop :=
  u.rep ∉ H ∧ IsSmooth (τ.comp P.split.projection) ∧ IsClosed (P.P : Set G) ∧
  ∃ (Q : Parabolic G) (ε : Conjugator P Q) (C C' : JacquetCell U)
    (q : C.domain ≃ₜ* C'.domain) (Λ : functionals U χ (P.ind (u.act τ)))
    (Λ' : functionals U χ (Q.ind (ε.toLift.act τ))),
    ε.rep = δ ∧ C.long ∈ H ∧ C'.long = δ * C.long * δ⁻¹ ∧
    (∀ n, (q n : G) = δ * (n : G) * δ⁻¹) ∧ MeasurePreserving q C.μ C'.μ ∧
    IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    JacquetValue C χ P (u.act τ) ω Λ ∧ JacquetValue C' χ Q (ε.toLift.act τ) ω Λ' ∧
    u.ExceptionalEquation ε τ T Λ' Λ

set_option maxHeartbeats 1800000 in
/-- Normalization for all Whittaker functionals in the outer branch,
with the dimension bound taken per inducing class. -/
def SignedOuterNormalizationStatement : Prop :=
  ∀ (X : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (X.B.group X.x).X]
    (δ : (X.B.group X.x).X) (U : Subgroup (X.B.group X.x).X) (χ : U →* ℂˣ),
    δ ∉ X.H → δ ^ 2 = 1 → U ≤ X.H → Outer.Preserves δ U χ →
    (∀ c : X.p.Class, FiniteDimensional ℂ (functionals U χ (X.R.ind X.p c)) ∧
      Module.finrank ℂ (functionals U χ (X.R.ind X.p c)) ≤ (if X.parabolic ≤ X.H then 2 else 1)) →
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
    ∀ (N : ∀ b, Subgroup (R.linear.points b)) (ψ : ∀ b, N b →* ℂˣ)
      (N₀ : Subgroup (X.B.group p.residual).X) (ξ : N₀ →* ℂˣ),
    SignedResidualGeneric X.B p.residual X.D z.s₀ ε₀ N₀ ξ →
    let L := fun b => functionals (N b) (ψ b) (R.linear.factor b).representation
    (∀ j, X.B.C.dim (p.gl j) < X.x.G.degree → Module.finrank ℂ (L (p.gl j)) = 1) →
    (∀ j, X.B.C.dim (p.gl j) < X.x.G.degree → ∀ ℓ : L (p.gl j),
      ℓ.val.comp (Y.T (p.gl j)).toLinearMap = ℓ.val) →
    ∀ (A : Subgroup (R.linear.Levi p)) (η : A →* ℂˣ),
    (∀ j (n : N (p.gl j)), ∃ a : A, a.val = (Pi.mulSingle j n.val, 1) ∧ η a = ψ _ n) →
    (∀ h : N₀, ∃ a : A, a.val = (1, h.val) ∧ η a = ξ h) →
    (∀ c : p.Class, Nontrivial (functionals U χ (R.ind p c)) →
      ∃ (Z : R.GenericRealization p c) (u : Lift Z.model.D Z.model.D)
        (ω : functionals A η (R.linear.inducing p c)),
        ω.val ≠ 0 ∧ u.rep = (Z.model.levi (1, ε₀) : (X.B.group X.x).X) * (Z.lift z.toWeyl).rep ∧
        let τ := Z.model.rep (R.linear.inducing p c)
        OuterEquationData X.H U χ δ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar z.toWeyl)) ω.val) →
    ∀ (c : X.p.Class) (ℓ : functionals U χ (X.R.ind X.p c)) y,
      ℓ.val (X.R.selfMap X.p X.z c (X.R.ind X.p c δ y)) = ℓ.val y

end Langlands.Endoscopy.Tempered

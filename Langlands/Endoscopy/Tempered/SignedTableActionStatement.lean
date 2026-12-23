import Langlands.Endoscopy.Tempered.SignedResidualPacketStatement
import Langlands.Endoscopy.Tempered.SignedBlockLinesStatement
import Langlands.Endoscopy.Tempered.ShiftedRealizationStatement
import Langlands.Endoscopy.Tempered.ClassicalGenericActionStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered

open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker

universe u v w i g r o a j t q f k m l d

/-- The ordinary equation of §1.8 on a parabolic model. A second
Whittaker functional is allowed when the parabolic and the long
representative are in a subgroup with an exterior involution. -/
def TableEquationData {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] {V : Type r} [AddCommGroup V] [Module ℂ V]
    (U : Subgroup G) (χ : U →* ℂˣ) (P : Parabolic G) (u : Lift P P)
    (τ : Representation ℂ P.M V) (T : (P.ind τ).IntertwiningMap (P.ind (u.act τ)))
    (ω : Module.Dual ℂ V) : Prop :=
  IsSmooth (τ.comp P.split.projection) ∧ IsClosed (P.P : Set G) ∧
  ∃ (C : JacquetCell U) (Λ : functionals U χ (P.ind τ))
    (Λu : functionals U χ (P.ind (u.act τ))),
    IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : P.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    JacquetValue C χ P τ ω Λ ∧ JacquetValue C χ P (u.act τ) ω Λu ∧
    u.WhittakerEquation τ T Λ Λu ∧
    ((Module.finrank ℂ (functionals U χ (P.ind τ)) = 1 ∧ Λ ≠ 0) ∨
     (FiniteDimensional ℂ (functionals U χ (P.ind τ)) ∧
      Module.finrank ℂ (functionals U χ (P.ind τ)) ≤ 2 ∧
      ∃ (H : Subgroup G) (δ : G), U ≤ H ∧ P.P ≤ H ∧ C.long ∈ H ∧
        δ ∉ H ∧ δ ^ 2 = 1 ∧ Outer.Preserves δ U χ))

set_option maxHeartbeats 2800000 in
/-- Ordinary normalized transport for the actual signed table. The
conclusion permits arbitrary repetition of the inducing classes. -/
def SignedTableActionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {D : Transfers.{u,v,w,i,g,r,o,a} B}
    (R : D.Operators) {x : Key K} [NonarchimedeanGroup (B.group x).X]
    (p : B.Presentation x) (z : p.Word),
    0 < p.t → B.Presents x → x.G.Tempered x.ψ →
    let y := p.residual
    B.Paired y → (B.packet y).MultiplicityFree →
    (∀ b : Key K, b.G = y.G → b.G.Smaller x.G → b.G.Tempered b.ψ → D.ECR2 b) →
    ∀ (ε : (B.group y).X), ResidualComponent B y z.s₀ ε →
    ∀ (N₀ : Subgroup (B.group y).X) (ξ : N₀ →* ℂˣ) (h₀ : N₀ ≤ residualGroup B y),
    ResidualSelection.{u,v,w,i,g,r,o,j,t,q} B y N₀ ξ h₀ →
    (ε ≠ 1 → 0 < y.G.degree ∧ Function.Injective (B.packet y).pairing ∧
      DetectsOuterGeneric B y D z.s₀ ε N₀ ξ) →
    ∀ (θ : ∀ b, MulAut (R.linear.points b)) (S : R.linear.Sources p θ)
      (N : ∀ b, Subgroup (R.linear.points b)) (ψ : ∀ b, N b →* ℂˣ),
    (∀ h, B.C.dim (p.gl h) < x.G.degree →
      let b := p.gl h
      let s := S b ⟨h, rfl⟩
      s.I.IsIrreducible ∧ (⟨s.N, s.χ⟩ : Σ A : Subgroup (R.linear.points b), A →* ℂˣ) =
        ⟨N b, ψ b⟩ ∧ TemperedGLCoordinates.{g,r,f,k} (B.C.dim b)
          (R.linear.factor b).representation (θ b) (N b) (ψ b)) →
    ∀ (Y : R.linear.Twists p) (F : R.LeviFactors p),
    R.linear.Descends p θ S Y → R.SignedLifts p Y → F.ProductIdentity Y z.toWeyl z.s₀ →
    ∀ (A : Subgroup (R.linear.Levi p)) (η : A →* ℂˣ),
    (∀ h (n : N (p.gl h)), ∃ a : A, a.val = (Pi.mulSingle h n.val, 1) ∧ η a = ψ _ n) →
    (∀ n : N₀, ∃ a : A, a.val = (1, n.val) ∧ η a = ξ n) →
    y.G.Smaller x.G ∧ (∀ h, B.C.dim (p.gl h) < x.G.degree) ∧
    (∀ b : (B.packet y).Occ, R.ScalarAt p Y z.toWeyl ((B.P y).family.centralRelations.mkQ z.s₀)
      ((B.packet y).toSupport b) (B.sign y b z.s₀)) ∧
    (∀ (c : p.Class) (ω : functionals A η (R.linear.inducing p c)),
      ω.val.comp (R.shifted p z.toWeyl z.s₀ ε c) = ω.val) ∧
    ∀ (U : Subgroup (B.group x).X) (χ : U →* ℂˣ),
    (∀ c : p.Class, Nontrivial (functionals U χ (R.ind p c)) →
      ∃ (Z : R.GenericRealization p c) (u : Lift Z.model.D Z.model.D)
        (ω : functionals A η (R.linear.inducing p c)),
        ω.val ≠ 0 ∧ u.rep = (Z.model.levi (1, ε) : (B.group x).X) * (Z.lift z.toWeyl).rep ∧
        let τ := Z.model.rep (R.linear.inducing p c)
        TableEquationData U χ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar z.toWeyl)) ω.val) →
    (∀ (c : p.Class) (ℓ : functionals U χ (R.ind p c)) v,
      ℓ.val (R.selfMap p z c v) = ℓ.val v) ∧
    ∀ {J : Type m} (c : J → p.Class) (Δ : ∀ h, Splitting.{g,max g r,l,d} (R.ind p (c h))),
      FixesGeneric (fun h => R.selfMap p z (c h)) Δ U χ

end Langlands.Endoscopy.Tempered

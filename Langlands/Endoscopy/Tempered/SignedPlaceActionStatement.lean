import Langlands.Endoscopy.Tempered.SignedTableActionStatement
import Langlands.Endoscopy.Tempered.SignedOuterDataStatement
import Langlands.Endoscopy.CoTempered.LeviProduct
import Langlands.Endoscopy.Classification.LocalIndex

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker
open scoped Classical

universe u v w i g r o a j t q f k

namespace TablePlace

set_option maxHeartbeats 2400000 in
/-- The inducing data common to the two Whittaker equations. The split
endpoint uses the trivial shift and needs no exterior representative. -/
structure SignedSource (P : TablePlace.{u,v,w,i,g,r,o,a}) where
  proper : 0 < P.p.t
  presents : P.B.Presents P.x
  tempered : P.x.G.Tempered P.x.ψ
  paired : P.B.Paired P.p.residual
  free : (P.B.packet P.p.residual).MultiplicityFree
  lower : ∀ b : Key P.K, b.G = P.p.residual.G → b.G.Smaller P.x.G →
    b.G.Tempered b.ψ → P.D.ECR2 b
  ε : (P.B.group P.p.residual).X
  N₀ : Subgroup (P.B.group P.p.residual).X
  ξ : N₀ →* ℂˣ
  residual :
    (ResidualComponent P.B P.p.residual P.z.s₀ ε ∧
      (∃ h : N₀ ≤ residualGroup P.B P.p.residual,
        ResidualSelection.{u,v,w,i,g,r,o,j,t,q} P.B P.p.residual N₀ ξ h) ∧
      (ε ≠ 1 → 0 < P.p.residual.G.degree ∧ Function.Injective (P.B.packet P.p.residual).pairing ∧
        DetectsOuterGeneric P.B P.p.residual P.D P.z.s₀ ε N₀ ξ)) ∨
    (P.B.TrivialEndpoint ∧ P.p.residual.G = Index.splitEven 0 ∧ ε = 1)
  θ : ∀ b, MulAut (P.R.linear.points b)
  sources : P.R.linear.Sources P.p θ
  N : ∀ b, Subgroup (P.R.linear.points b)
  ψ : ∀ b, N b →* ℂˣ
  coords : ∀ h, P.B.C.dim (P.p.gl h) < P.x.G.degree →
    let b := P.p.gl h
    let s := sources b ⟨h, rfl⟩
    s.I.IsIrreducible ∧ (⟨s.N, s.χ⟩ : Σ H : Subgroup (P.R.linear.points b), H →* ℂˣ) =
      ⟨N b, ψ b⟩ ∧ TemperedGLCoordinates.{g,r,f,k} (P.B.C.dim b)
        (P.R.linear.factor b).representation (θ b) (N b) (ψ b)
  Y : P.R.linear.Twists P.p
  F : P.R.LeviFactors P.p
  descends : P.R.linear.Descends P.p θ sources Y
  lifts : P.R.SignedLifts P.p Y
  matching : CoTempered.LeviProduct.Matching F P.z.toWeyl P.z.s₀ ε Y
  A : Subgroup (linearGroup P)
  α : A →* ℂˣ
  axis : ∀ h (n : N (P.p.gl h)), ∃ a : A, a.val = Pi.mulSingle h n.val ∧ α a = ψ _ n
  projects : ∀ a : A, ∀ h, a.val h ∈ N (P.p.gl h)

namespace SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

set_option maxHeartbeats 1800000 in
/-- The ordinary Jacquet equation on classes with a Whittaker functional. -/
def Ordinary (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) : Prop :=
  ∀ c : P.p.Class, Nontrivial (functionals U χ (P.R.ind P.p c)) →
    ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D)
      (ω : functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)),
      ω.val ≠ 0 ∧ u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) *
        (Z.lift P.z.toWeyl).rep ∧
      let τ := Z.model.rep (P.R.linear.inducing P.p c)
      TableEquationData U χ Z.model.D u τ
        (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) ω.val

set_option maxHeartbeats 2200000 in
/-- The exterior detector and heredity geometry with the exceptional
Jacquet equation for nonzero inducing functionals. -/
def Exterior : Prop :=
  let s := P.p.component P.z + (P.B.P P.x).sArthur
  P.B.C.kind (P.B.P P.x).group = .evenO ∧ s ∉ (P.B.P P.x).family.plus ∧
  (∃ n, Nonempty (P.R.Splitting P.p n)) ∧
  ∃ (δ : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ),
    δ ∉ P.H ∧ δ ^ 2 = 1 ∧ U ≤ P.H ∧ Outer.Preserves δ U χ ∧
    DetectsOuterGeneric P.B P.x P.D s δ U χ ∧
    (∀ h, Outer.AtMostOne U χ (packetRep P.B P.x h)) ∧
    (∀ b, Outer.AtMostOne S.N₀ S.ξ (residualPart P b)) ∧
    Branch P U χ S.A S.α S.N₀ S.ξ ∧
    ∀ (c : P.p.Class) (ω : functionals (S.A.prod S.N₀) (character S.α S.ξ)
      (P.R.linear.inducing P.p c)), ω.val ≠ 0 →
      ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep (P.R.linear.inducing P.p c)
        OuterEquationData P.H U χ δ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) ω.val

end SignedSource
end TablePlace

set_option maxHeartbeats 1500000 in
/-- The two generic actions at the same signed place, from a single
nonvanishing general linear match in the paired Levi identity. -/
def SignedPlaceActionStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}),
    (∀ (N : Subgroup (P.B.group P.x).X) (η : N →* ℂˣ), S.Ordinary N η →
      ∀ (c : P.p.Class) (ℓ : functionals N η (P.R.ind P.p c)) y,
        ℓ.val (P.R.selfMap P.p P.z c y) = ℓ.val y) ∧
    (∀ [NonarchimedeanGroup P.H], S.Exterior → P.OuterData)

end Langlands.Endoscopy.Tempered

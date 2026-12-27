import Langlands.Endoscopy.Tempered.ArthurTranslationStatement
import Langlands.Endoscopy.Tempered.ArthurActionStatement
import Langlands.Endoscopy.Tempered.PinnedBranchesStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Packet CoTempered PacketTable.Transfers Whittaker
open GenericIntertwining InducedWhittaker FiniteLocal
open scoped Classical

universe u v k i g r o a j t q f h d b l z c₁ c₂ c₃ x₁ x₂ x₃ x₄

/-- The regular section and pinned comparison at a Levi shift. Use one
open chart for all nonzero inducing forms at this class. -/
def ShiftedCharts {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {D : Parabolic G} {Ω : Type*} [Monoid Ω] {τ : Representation ℂ D.M V}
    {w : Ω → Lift D D} {κ : Ω → ℂ} {F : ∀ π : Representation ℂ D.M V, SameLeviFamily D.M π}
    (A : ArthurOperatorData.{g,r,d,b,l,_} τ w κ F) (a : Ω) (u : Lift D D)
    {n : ℕ} (σ : SignedPermutation n) (H U : Subgroup G) (χ : U →* ℂˣ) (δ : G)
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  (δ ∉ H → u.rep ∉ H) ∧ IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
  ∃ C : JacquetCell U, C.long ∈ H ∧ IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun p : D.P × C.domain => (p.1 : G) * C.long⁻¹ * (p.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    ∀ (ω : L), ω.val ≠ 0 → ∀ hp : u.pullback = (w a).pullback,
      ArthurTranslation.{g,r,z} σ δ χ C u τ (hp.symm ▸ A.line a) (arthurLambda A a) ω.val

set_option maxHeartbeats 2600000 in
/-- Each class with inducing functionals uses its given packet realization. -/
def TablePlace.SignedSource.Charts {P : TablePlace.{u,v,k,i,g,r,o,a}}
    [NonarchimedeanGroup (P.B.group P.x).X] [SecondCountableTopology (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,k,i,g,r,o,a,j,t,q,f,h}) (e : Equiv.Perm (Fin P.p.t))
    (Z : ∀ c : P.p.Class, P.R.GenericRealization P.p c)
    (A : ∀ c, ArthurOperatorData.{g,r,d,b,l,0} ((Z c).model.rep (P.R.linear.inducing P.p c))
      (Z c).lift (Z c).scalar (Z c).family)
    (H U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (δ : (P.B.group P.x).X) : Prop :=
  ∀ c : P.p.Class,
    let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) (P.R.linear.inducing P.p c)
    Nontrivial L → ∃ u : Lift (Z c).model.D (Z c).model.D,
      u.rep = ((Z c).model.levi (1, S.ε) : (P.B.group P.x).X) * ((Z c).lift P.z.toWeyl).rep ∧
      ShiftedCharts.{g,r,d,b,l,z,0} (A c) P.z.toWeyl u (P.rootWord e) H U χ δ L

set_option maxHeartbeats 4200000 in
/-- Ordinary generic actions, including the two translates at the split
endpoint, and exterior normalization in both residual ranges. -/
def ArthurBranchesStatement : Prop :=
  ∀ (P : TablePlace.{u,v,k,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] [LocallyCompactSpace P.H]
    (S : P.SignedSource.{u,v,k,i,g,r,o,a,j,t,q,f,h})
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (e : Equiv.Perm (Fin P.p.t))
    (Z : ∀ c : P.p.Class, P.R.GenericRealization P.p c)
    (A : ∀ c, ArthurOperatorData.{g,r,d,b,l,0} ((Z c).model.rep (P.R.linear.inducing P.p c))
      (Z c).lift (Z c).scalar (Z c).family),
    let charts := S.Charts.{u,v,k,i,g,r,o,a,j,t,q,f,h,d,b,l,z} e Z A
    let endpoint := P.B.TrivialEndpoint ∧ P.p.residual.G = Index.splitEven 0
    (∀ H, (endpoint ∨ ∀ b, Outer.AtMostOne S.N₀ S.ξ (residualPart P b)) →
      S.OrdinaryCells U χ H → charts H U χ 1 →
      S.Ordinary U χ ∧ P.GenericActions.{u,v,k,i,g,r,o,a,c₁,c₂,c₃,x₁,x₂,x₃,x₄} U χ) ∧
    (∀ (δ : (P.B.group P.x).X)
      (hδ : ExteriorDatum P.B P.x P.D (P.p.component P.z + (P.B.P P.x).sArthur) δ U χ),
      let hu : U ≤ P.H := hδ.2.2.2.2.2.1
      (∃ n, Nonempty (P.R.Splitting P.p n)) →
      ((0 < P.p.residual.G.degree ∧ S.ConnectedLines ∧
        Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) ∧
        ∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∨
       (endpoint ∧ Nonempty P.residualOcc ∧ P.parabolic ≤ P.H ∧
        Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
          (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom) (S.A.prod S.N₀) (character S.α S.ξ) ∧
        ∀ b, IsSmooth ((P.inducingAt b).comp (project P)))) →
      charts P.H U χ δ → (S.Exterior ∨ S.ExteriorCell) ∧ P.OuterData)

end Langlands.Endoscopy.Tempered

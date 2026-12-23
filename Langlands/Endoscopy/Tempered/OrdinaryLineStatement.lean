import Langlands.Endoscopy.Tempered.SignedPlaceActionStatement
import Langlands.Endoscopy.GenericIntertwining.PinnedApplication

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker
open scoped Classical

universe u v w i g r o a j t q f k l

section Line
open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

/-- Rank-one charts on a line for a specified operator at zero, together
with the Jacquet geometry on its two sides. -/
def RegularLine {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (H U : Subgroup G) (χ : U →* ℂˣ)
    (D : Parabolic G) (w : Lift D D) (τ : Representation ℂ D.M V)
    (T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))) (ω : Module.Dual ℂ V) : Prop :=
  IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
  ∃ (p : ℕ) (_hp : Fact p.Prime) (F : PadicField.{l} p) (E : LocalFactor.CommonClosure.Extension F)
    (x : PairAssembly.{l,l} F E m) (d : Direction m) (roots : List (Root m))
    (A : ArthurLine (InversionField F E)) (s : ℂ)
    (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w.act (π z))))
    (y : w.LineEvaluations π J R),
    A.Decomposes roots (x.line d) ∧ x.Transport σ ∧ roots.Nodup ∧
    roots.toFinset = inversions σ ∧ s ∈ y.S ∧ x.PinnedLine d σ y s ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ b : D.sections (π z), R z b = (A.scalar x.lam z)⁻¹ • J z b) ∧
    y.U = U ∧ HEq y.χ χ ∧ y.ω = ω ∧ π 0 = τ ∧ HEq (R 0) T ∧
    y.cell.long ∈ y.K ∧ y.cell.long ∈ H ∧ IsClosed (y.cell.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : D.P × y.cell.domain =>
      (b.1 : G) * y.cell.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((y.χ.comp (Subgroup.inclusion y.cell.le)).ker : Set y.cell.domain) ∧
    JacquetValue y.cell y.χ D (w.act (π 0)) y.ω (y.Ωw 0)

end Line

namespace TablePlace

/-- The signed permutation in root coordinates. The table indexes flips
by their target, while the inversion product indexes signs by their source. -/
def rootWord (P : TablePlace.{u,v,w,i,g,r,o,a}) (e : Equiv.Perm (Fin P.p.t)) :
    SignedPermutation P.p.t where
  perm := e.trans (P.z.perm.trans e.symm)
  neg h := decide (P.z.flip (P.z.perm (e h)) ≠ 0)

namespace SignedSource
open FiniteLocal

variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

set_option maxHeartbeats 1400000 in
/-- Use a full Bruhat decomposition or a connected decomposition and
one translate. In the latter case the long representative lies in `P.H`. -/
def OrdinaryCells (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ)
    (H : Subgroup (P.B.group P.x).X) : Prop :=
  (H = ⊤ ∧ Cells P.parabolic (model P).project (model P).half U χ
    (S.A.prod S.N₀) (character S.α S.ξ) ∧
    ∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) ∨
  (H = P.H ∧ P.parabolic ≤ P.H ∧ ∃ (δ : (P.B.group P.x).X) (hu : U ≤ P.H),
    δ ∉ P.H ∧ δ * δ = 1 ∧ (∀ x : (P.B.group P.x).X, x ∈ P.H ∨ ∃ h : P.H, x = δ * h) ∧
    Outer.Preserves δ U χ ∧
    Cells (intersection P) (project P) (half P) (U.subgroupOf P.H)
      (χ.comp (Subgroup.subgroupOfEquivOfLe hu).toMonoidHom)
      (S.A.prod S.N₀) (character S.α S.ξ) ∧
    ∀ b, IsSmooth ((P.inducingAt b).comp (project P)))

end SignedSource
end TablePlace

set_option maxHeartbeats 2400000 in
/-- Derive the ordinary input of the signed place action from the
rank-one comparison and hereditary geometry. -/
def OrdinaryLineStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [NonarchimedeanGroup P.H] [SecondCountableTopology (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (H : Subgroup (P.B.group P.x).X)
    (e : Equiv.Perm (Fin P.p.t)),
    (∀ b, Outer.AtMostOne S.N₀ S.ξ (residualPart P b)) → S.OrdinaryCells U χ H →
    (∀ (c : P.p.Class) (ω : functionals (S.A.prod S.N₀) (character S.α S.ξ)
      (P.R.linear.inducing P.p c)), ω.val ≠ 0 →
      ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep (P.R.linear.inducing P.p c)
        RegularLine.{g,r,l} (P.rootWord e) H U χ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) ω.val) →
    S.Ordinary U χ

end Langlands.Endoscopy.Tempered

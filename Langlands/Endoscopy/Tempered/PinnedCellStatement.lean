import Langlands.Endoscopy.Tempered.CommonCellStatement

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification Langlands.Endoscopy.Classification.PacketTable
open GenericIntertwining Whittaker InducedWhittaker FiniteLocal
open scoped Classical

universe u v w i g r o a j t q f k l

section Line
open Filter InversionProduct SignedPermutation ClassicalTable
open Langlands.LocalFactor.CommonClosure
open scoped _root_.Topology

/-- Pinned rank-one comparisons for the same operator, with a common
cell and independent continuation data for each inducing functional. -/
def PinnedCell {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V]
    {m : ℕ} (σ : SignedPermutation m) (U : Subgroup G) (χ : U →* ℂˣ)
    (D : Parabolic G) (w : Lift D D) (τ : Representation ℂ D.M V)
    (T : (D.ind τ).IntertwiningMap (D.ind (w.act τ)))
    (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
  ∃ C : JacquetCell U, IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : D.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    ∀ ω : L, ω.val ≠ 0 →
    ∃ (p : ℕ) (_hp : Fact p.Prime) (F : PadicField.{l} p)
      (E : LocalFactor.CommonClosure.Extension F) (x : PairAssembly.{l,l} F E m)
      (d : Direction m) (roots : List (Root m)) (A : ArthurLine (InversionField F E)) (s : ℂ)
      (π : ℂ → Representation ℂ D.M V)
      (J R : ∀ z, (D.ind (π z)).IntertwiningMap (D.ind (w.act (π z))))
      (y : w.LineEvaluations π J R),
      A.Decomposes roots (x.line d) ∧ x.Transport σ ∧ roots.Nodup ∧
      roots.toFinset = inversions σ ∧ s ∈ y.S ∧ x.PinnedLine d σ y s ∧
      (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ b : D.sections (π z), R z b = (A.scalar x.lam z)⁻¹ • J z b) ∧
      y.U = U ∧ HEq y.χ χ ∧ HEq y.cell C ∧ y.ω = ω.val ∧ π 0 = τ ∧ HEq (R 0) T ∧
      y.cell.long ∈ y.K ∧ JacquetValue y.cell y.χ D (w.act (π 0)) y.ω (y.Ωw 0)

end Line

namespace TablePlace.SignedSource
variable {P : TablePlace.{u,v,w,i,g,r,o,a}} (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})

/-- Connected multiplicity one on irreducible subrepresentations of
residual restrictions. The trivial endpoint needs no such input. -/
def ConnectedLines : Prop :=
  ¬ Subsingleton (P.B.group P.p.residual).X →
  ∀ (h : S.N₀ ≤ residualGroup P.B P.p.residual) (b : P.residualOcc)
    (V : Type r) [AddCommGroup V] [Module ℂ V]
    (ρ : Representation ℂ (residualGroup P.B P.p.residual) V),
    IsAdmissible ρ → ρ.IsIrreducible →
    ∀ f : ρ.IntertwiningMap (residualRep P.B P.p.residual b), Function.Injective f →
      Outer.AtMostOne (S.N₀.subgroupOf (residualGroup P.B P.p.residual))
        (S.ξ.comp (Subgroup.subgroupOfEquivOfLe h).toMonoidHom) ρ

end TablePlace.SignedSource

set_option maxHeartbeats 2400000 in
/-- Supply the full-group Jacquet equations from pinned comparisons on
one cell per inducing class, using only connected multiplicity one. -/
def PinnedCellStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k})
    (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ) (e : Equiv.Perm (Fin P.p.t)),
    S.ConnectedLines →
    Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) →
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) →
    (∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) π
      Nontrivial L → ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep π
        PinnedCell.{g,r,l} (P.rootWord e) U χ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) L) →
    S.CommonCell U χ

end Langlands.Endoscopy.Tempered

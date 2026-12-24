import Langlands.Endoscopy.Tempered.ExteriorCellStatement
import Langlands.Endoscopy.Tempered.PinnedCellStatement
import Langlands.Endoscopy.Tempered.OuterConjugateCell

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

/-- Pinned comparison on the residual lift from the conjugated
parabolic, with the normalized operator specified after translation. -/
def PinnedExteriorLine {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {m : ℕ} (σ : SignedPermutation m)
    {U : Subgroup G} (χ : U →* ℂˣ) (C C' : JacquetCell U)
    {D Q : Parabolic G} (ε : Conjugator D Q) (w : Lift D D) (τ : Representation ℂ D.M V)
    (T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))) (ω : Module.Dual ℂ V) : Prop :=
  ∃ (p : ℕ) (_hp : Fact p.Prime) (F : PadicField.{l} p)
    (E : LocalFactor.CommonClosure.Extension F) (x : PairAssembly.{l,l} F E m)
    (d : Direction m) (roots : List (Root m)) (A B : ArthurLine (InversionField F E)) (s : ℂ)
    (π : ℂ → Representation ℂ D.M V)
    (J R : ∀ z, (Q.ind (ε.toLift.act (π z))).IntertwiningMap
      (D.ind ((ε.residual w).act (ε.toLift.act (π z)))))
    (y : (ε.residual w).LineEvaluations (fun z => ε.toLift.act (π z)) J R),
    A.Decomposes roots (x.line d) ∧ x.Transport σ ∧ roots.Nodup ∧
    roots.toFinset = inversions σ ∧ s ∈ y.S ∧ x.PinnedLine d σ y s ∧
    B.roots.Perm A.roots ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 0 = A.L z 0) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), B.L z 1 = A.L z 1) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), B.epsilon z 0 = A.epsilon z 0) ∧
    (∀ᶠ z in 𝓝[≠] (0 : ℂ), ∀ b : Q.sections (ε.toLift.act (π z)),
      R z b = (B.scalar x.lam z)⁻¹ • J z b) ∧
    y.U = U ∧ HEq y.χ χ ∧ HEq y.cell C' ∧ y.ω = ω ∧ π 0 = τ ∧
    HEq (ε.translate w (π 0) (R 0)) T ∧ ε.rep ∈ y.K ∧ y.cell.long ∈ y.K ∧
    ∃ C₀ : JacquetCell y.U, HEq C₀ C ∧ JacquetValue C₀ y.χ D (w.act (π 0)) y.ω
      (ε.target w (π 0) (y.Ωw 0))

/-- Use one cell for all nonzero forms at a class. The cell on the
conjugate parabolic is equipped with the image measure. -/
def PinnedExterior {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
    [NonarchimedeanGroup G] [MeasurableSpace G] [BorelSpace G] [SecondCountableTopology G]
    {V : Type r} [AddCommGroup V] [Module ℂ V] {m : ℕ} (σ : SignedPermutation m)
    (H U : Subgroup G) (χ : U →* ℂˣ) (δ : G) (hδ : Outer.Preserves δ U χ)
    (D : Parabolic G) (w : Lift D D) (τ : Representation ℂ D.M V)
    (T : (D.ind τ).IntertwiningMap (D.ind (w.act τ))) (L : Submodule ℂ (Module.Dual ℂ V)) : Prop :=
  w.rep ∉ H ∧ IsSmooth (τ.comp D.split.projection) ∧ IsClosed (D.P : Set G) ∧
  ∃ C : JacquetCell U, C.long ∈ H ∧ IsClosed (C.domain : Set G) ∧
    Topology.IsOpenEmbedding (fun b : D.P × C.domain => (b.1 : G) * C.long⁻¹ * (b.2 : G)) ∧
    IsOpen ((χ.comp (Subgroup.inclusion C.le)).ker : Set C.domain) ∧
    ∀ ω : L, ω.val ≠ 0 → PinnedExteriorLine.{g,r,l} σ χ C
      (C.conj δ fun _ hn => hδ.conj_mem (C.le hn)) (D.conjugator δ) w τ T ω.val

end Line

set_option maxHeartbeats 2400000 in
/-- Pinned exterior comparisons and connected multiplicity one give
the full-cell exterior input at positive even orthogonal residual degree. -/
def PinnedExteriorStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) [NonarchimedeanGroup (P.B.group P.x).X]
    [SecondCountableTopology (P.B.group P.x).X]
    (S : P.SignedSource.{u,v,w,i,g,r,o,a,j,t,q,f,k}) (e : Equiv.Perm (Fin P.p.t)),
    let s := P.p.component P.z + (P.B.P P.x).sArthur
    P.B.C.kind (P.B.P P.x).group = .evenO → s ∉ (P.B.P P.x).family.plus →
    (∃ n, Nonempty (P.R.Splitting P.p n)) →
    0 < P.p.residual.G.degree → S.ConnectedLines →
    ∀ (δ : (P.B.group P.x).X) (U : Subgroup (P.B.group P.x).X) (χ : U →* ℂˣ),
    δ ∉ P.H → δ ^ 2 = 1 → U ≤ P.H → ∀ hδ : Outer.Preserves δ U χ,
    DetectsOuterGeneric P.B P.x P.D s δ U χ →
    (∀ h, Outer.AtMostOne U χ (packetRep P.B P.x h)) →
    Cells P.parabolic (model P).project (model P).half U χ (S.A.prod S.N₀) (character S.α S.ξ) →
    (∀ b, IsSmooth ((P.inducingAt b).comp (model P).project)) →
    (∀ c : P.p.Class,
      let π := P.R.linear.inducing P.p c
      let L := functionals (S.A.prod S.N₀) (character S.α S.ξ) π
      Nontrivial L → ∃ (Z : P.R.GenericRealization P.p c) (u : Lift Z.model.D Z.model.D),
        u.rep = (Z.model.levi (1, S.ε) : (P.B.group P.x).X) * (Z.lift P.z.toWeyl).rep ∧
        let τ := Z.model.rep π
        PinnedExterior.{g,r,l} (P.rootWord e) P.H U χ δ hδ Z.model.D u τ
          (u.normalizedOperator τ (Z.family τ) (Z.scalar P.z.toWeyl)) L) →
    S.ExteriorCell

end Langlands.Endoscopy.Tempered

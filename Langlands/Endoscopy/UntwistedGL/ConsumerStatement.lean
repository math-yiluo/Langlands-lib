import Langlands.Endoscopy.UntwistedGL.CoTemperedRowsStatement
import Langlands.Endoscopy.CoTempered.SortedModel
import Langlands.Endoscopy.CoTempered.MaximalReduction

/-! # The untwisted identity in the two parabolic models -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL
open _root_.Langlands.Endoscopy.Classification (ParabolicModel)
open CoTempered.MainDiagram

universe u z g r i o v w k m a

set_option maxHeartbeats 2400000
set_option maxRecDepth 9000
set_option backward.isDefEq.respectTransparency.types false

section Comparison

variable {G M : Type g} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
    [Group M] [TopologicalSpace M] {P : ParabolicModel G M}
    {V : Type r} [AddCommGroup V] [Module ℂ V] {ρ : Representation ℂ M V}
    {x : P.Lift} (op : ParabolicModel.Operator ρ x)

abbrev Sections (P : ParabolicModel G M) (ρ : Representation ℂ M V) :=
  Induction.SmoothFunctions P.P (twist P.half.toMonoidHom (ρ.comp P.project))

/-- Induction of the extension on the target of the normalized intertwiner. -/
def extendLevi :
    (P.ind (ρ.comp x.act.symm.toMonoidHom)).IntertwiningMap (P.ind ρ) :=
  let e : Representation.IntertwiningMap ((ρ.comp x.act.symm.toMonoidHom).comp P.project)
      (ρ.comp P.project) :=
    { toLinearMap := op.extension.toLinearEquiv.toLinearMap
      isIntertwining' p := op.extension.toIntertwiningMap.isIntertwining' (P.project p) }
  Induction.smoothInducedMap P.P (twistIntertwining P.half.toMonoidHom e)

/-- Separate comparisons for the normalized operator and the induced extension.
The source and target sections can live in different realizations from the
block inductions. -/
def Compares {p : ℕ} [Fact p.Prime] (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    {n : ℕ} (B : BlockShape n) (π' π : Blocks.{u,max u z} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length)) (e : BlockEquivalences F.canonicalTopologicalData B π' π)
    (s : Fin B.length → ℂ) : Prop :=
  let T := F.canonicalTopologicalData
  letI := T.topology
  ∃ (src : Sections P ρ ≃ₗ[ℂ] (induced T B π s : Type (max u z)))
    (tgt : Sections P (ρ.comp x.act.symm.toMonoidHom) ≃ₗ[ℂ] (induced T B π' s : Type (max u z))),
    (∀ R : InducedMap T B π s π' s, IsNormalizedTo.{u,z} F ψ ν σ R →
      ∀ f, tgt (op.normalized f) = R (src f)) ∧
    ∀ f, src (extendLevi op f) = induceBlocks T B π' π e s (tgt f)

/-- A GL piece of the sorted model at a common complex shift. -/
def EqualModel : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (n : ℕ) (B : BlockShape n) (π' π : Blocks.{u,max u z} F.canonicalTopologicalData B)
    (σ : Equiv.Perm (Fin B.length)) (e : BlockEquivalences F.canonicalTopologicalData B π' π)
    (s : ℂ),
    letI := F.canonicalTopologicalData.topology
    0 < n ∧ (∀ i, (π i).representation.IsIrreducible ∧ F.canonicalTopologicalData.IsTempered
      (π i).representation) ∧
    LeviNormalized.{u,z} F ψ B π' π σ e ∧
    Compares.{u,z,g,r} op F ψ ν B π' π σ e (fun _ => s)

/-- A GL operator on the unitary images of strict tempered rows, with
specified permutation in the order of the block shape. -/
def RowModel {n : ℕ} (B : BlockShape n) (σ : Equiv.Perm (Fin B.length)) : Prop :=
  ∃ (p : ℕ) (_ : Fact p.Prime) (F : PadicField.{u} p)
    (ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier)
    (ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ)
    (S : BlockRefinement B)
    (δ' δ : ∀ i, Blocks.{u,max u z} F.canonicalTopologicalData (S i))
    (v₀ : ∀ i, Fin (S i).length → ℝ)
    (Q' : RowFamilies F B S δ' (rowReversals B S))
    (Q : RowFamilies F B S δ (rowReversals B S))
    (r : Equiv.Perm (Fin (B.flatten S).length))
    (e : ∀ i, BlockEquivalences F.canonicalTopologicalData (S i) (δ' i) (δ i)),
    let T := F.canonicalTopologicalData
    let D := B.flatten S
    let π' := firstBlocks F B S δ'
    let π := firstBlocks F B S δ
    let a := firstEquivalences.{u,z} F B S δ' δ e
    let J' := rowImages.{u,z} F B S δ' v₀ Q'
    let J := rowImages.{u,z} F B S δ v₀ Q
    0 < n ∧ PermutedRows.{u,z} F B S δ' δ v₀ Q' Q σ ∧
    TemperedRows F B S δ ∧ (∀ i, StrictAnti (v₀ i)) ∧
    RegularRows F B S δ (rowReversals B S) v₀ ψ ν Q ∧
    UnitaryRowQuotients F B S δ v₀ J ∧
    Antitone (fun i => (firstParameter B S v₀ (r i)).re) ∧
    LeviNormalized.{u,z} F ψ (permutedShape D r⁻¹)
      (permutedBlocks r⁻¹ π') (permutedBlocks r⁻¹ π)
      (r⁻¹ * refinedPermutation B S σ * r) (reorderedEquivalences T D π' π a r) ∧
    ∃ b, DescendsOnRows.{u,z} F B S δ' δ v₀ Q' Q e b ∧
      Compares.{u,z,g,r} op F ψ ν B J' J σ b 0

end Comparison

section Merged

variable {B : CoTempered.Blocks.{u,v,w}} {S T : CoTempered.Level.{u,v,w,i,g,r,o,a} B}
    {t : ℕ} {D : CoTempered.Presentation.{u,v,w,i,g,r,o,k,m,a} S T t}

/-- The parabolic model with the exact section space of a merged induction. -/
def mergedModel (A : D.Merged)
    (hc : IsClosed (A.shape.parabolic B.E : Set (GeneralLinear A.rank B.E))) :
    ParabolicModel (GeneralLinear A.rank B.E) (A.shape.Levi B.E) where
  P := A.shape.parabolic B.E
  closed := hc
  project := A.shape.leviProjection B.E
  lift := A.shape.leviInParabolic B.E
  section_eq := A.shape.leviProjection_section B.E
  contProject := (A.shape.leviProjectionContinuous B.E).continuous
  contLift := (A.shape.leviInParabolicContinuous B.E).continuous
  half := A.shape.inflateCharacter A.half

/-- Read a presentation permutation in the reverse order used by the merged Levi. -/
def outsideFirst (A : D.Merged) (σ : Equiv.Perm (Fin t)) : Equiv.Perm (Fin A.shape.length) :=
  A.order.symm.trans (σ.trans A.order)

end Merged

/-- Applications to the hypotheses of `Decomposition.stages` and to
`Presentation.Permutations.Normalized`, including the self-map identities. -/
def ConsumerStatement : Prop :=
  EqualExponentStatement.{u,z} → CoTemperedRowsStatement.{u,z} →
  (∀ {X : CoTempered.StarData.{u,g,r,i,o}} {A : SortedModel X} (D : A.Decomposition),
    (∀ p ∈ D.pieces, EqualModel.{u,z,g,r} p.op) → ∀ p ∈ D.pieces, p.op.selfMap = 1) ∧
  ∀ {B : CoTempered.Blocks.{u,v,w}} {S T : CoTempered.Level.{u,v,w,i,g,r,o,a} B}
    {t : ℕ} {D : CoTempered.Presentation.{u,v,w,i,g,r,o,k,m,a} S T t}
    (Q : D.Permutations)
    (hc : IsClosed (Q.gl.shape.parabolic B.E : Set (GeneralLinear Q.gl.rank B.E)))
    (w : {σ : Equiv.Perm (Fin t) // ∀ j, D.block (σ j) = D.block j} → (mergedModel Q.gl hc).Lift)
    (op : ∀ σ, ParabolicModel.Operator Q.gl.levi.representation (w σ)),
    (∀ σ, Q.R σ = (op σ).selfMap.toLinearMap) →
    (∀ σ, RowModel.{u,z,u,r} (op σ) Q.gl.shape (outsideFirst Q.gl σ.val)) →
    (∀ σ, (op σ).selfMap = 1) ∧ Q.Normalized

end Langlands.Endoscopy.UntwistedGL

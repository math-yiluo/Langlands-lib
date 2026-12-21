import Langlands.Endoscopy.UntwistedGL.ConsumerStatement
import Langlands.Endoscopy.TwistedGL.TemperedFromJacquetProof

/-! # Transport to the sorted and merged inductions -/

noncomputable section

namespace Langlands.Endoscopy.UntwistedGL

open GeneralLinear Geometric HarmonicAnalysis NormalizedIntertwining TwistedGL
  GenericIntertwining.BlockModels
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
    {x : P.Lift} {op : ParabolicModel.Operator ρ x}

theorem Compares.selfMap {p : ℕ} [Fact p.Prime] {F : PadicField.{u} p}
    {ψ : letI := F.canonicalTopologicalData.topology; UnitaryAdditiveCharacter F.Carrier}
    {ν : LocalFactor.PadicAbelian.SelfDualHaar F.canonicalTopologicalData ψ}
    {n : ℕ} {B : BlockShape n} {π' π : Blocks.{u,max u z} F.canonicalTopologicalData B}
    {σ : Equiv.Perm (Fin B.length)} {e : BlockEquivalences F.canonicalTopologicalData B π' π}
    {s : Fin B.length → ℂ}
    (c : Compares.{u,z,g,r} op F ψ ν B π' π σ e s)
    (hi : BlockIdentity.{u,z} F ψ ν B π' π σ e s) : op.selfMap = 1 := by
  obtain ⟨src, tgt, h₁, h₂⟩ := c
  obtain ⟨⟨R, hR, -⟩, h⟩ := hi
  apply Representation.IntertwiningMap.ext
  apply LinearMap.ext
  intro f
  change extendLevi op (op.normalized f) = f
  apply src.injective
  rw [h₂, h₁ R hR]
  exact DFunLike.congr_fun (h R hR) (src f)

theorem EqualModel.selfMap (hm : EqualModel.{u,z,g,r} op)
    (he : EqualExponentStatement.{u,z}) : op.selfMap = 1 := by
  obtain ⟨p, hp, F, ψ, ν, n, B, π', π, σ, e, s, hn, ht, hl, c⟩ := hm
  let := F.canonicalTopologicalData.topology
  refine c.selfMap (he F ψ ν hn B π' π σ e (fun _ => s) ht ?_ rfl (fun _ _ => rfl) hl)
  intro j
  obtain ⟨h, hδ, -⟩ := hl
  refine (blockRankIso_of_index_eq π (σ.symm_apply_apply j).symm).trans ?_
  refine (blockRankIso_of_heq h hδ (σ j) (σ j) rfl).trans ?_
  exact _root_.Langlands.Classification.RankIso.of_iso (SmoothRep.mkIso (e (σ j)))

theorem RowModel.selfMap {n : ℕ} {B : BlockShape n} {σ : Equiv.Perm (Fin B.length)}
    (hm : RowModel.{u,z,g,r} op B σ) (he : EqualExponentStatement.{u,z})
    (hr : CoTemperedRowsStatement.{u,z}) : op.selfMap = 1 := by
  obtain ⟨p, hp, F, ψ, ν, S, δ', δ, v₀, Q', Q, r, e,
    hn, hσ, ht, hv, hQ, hu, hord, hl, b, hb, c⟩ := hm
  exact c.selfMap ((hr he F ψ ν hn B S δ' δ v₀ Q' Q σ r e hσ ht hv hQ hu hord hl).2 b hb)

end Comparison

theorem consumer : ConsumerStatement.{u,z,g,r,i,o,v,w,k,m,a} := by
  intro he hr
  constructor
  · intro X A D h p hp
    exact (h p hp).selfMap he
  · intro B S T t D Q hc w op hR h
    have hOp : ∀ σ, (op σ).selfMap = 1 := fun σ => (h σ).selfMap he hr
    refine ⟨hOp, ?_⟩
    intro σ
    rw [hR, hOp]
    rfl

/-- Assemble the sorted top stages from the comparisons for the GL pieces. -/
def sortedStages {X : CoTempered.StarData.{u,g,r,i,o}} {A : SortedModel X}
    (D : A.Decomposition) (C : Column A.P₂ X.I) (paired : X.I.act.IntertwiningMap X.I.act)
    (he : EqualExponentStatement.{u,z}) (h : ∀ p ∈ D.pieces, EqualModel.{u,z,g,r} p.op) :
    CoTempered.StarMaps.TopStages.{u,g,r,i,o,r} (D.maps C paired) :=
  D.stages C paired (fun p hp => (h p hp).selfMap he)

end Langlands.Endoscopy.UntwistedGL

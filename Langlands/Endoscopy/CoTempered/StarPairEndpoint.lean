import Langlands.Endoscopy.CoTempered.StarEndpointProjection
import Langlands.Endoscopy.CoTempered.StarPairSegment
import Langlands.Endoscopy.Classification.LeviSignedAction

/-! # Testing an equal pair on the inducing linear factor -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet Aubert.General GeneralLinear AubertLevi ECR
open StarPairColumn StarPairSegment
open scoped Classical
universe t v k i g r o a w u

/-- An endpoint coefficient on the linear factor alone. The tested
subgroups have trivial residual projection. -/
def TableLevi.LinearProjection {V : Type t} [Group V] [TopologicalSpace V]
    {K : Option (Quadratic V)} {B : PacketTable.{t,v,k,i,g,r,o} K} {H H' : B.C.G}
    {E : Type u} [Field E] [TopologicalSpace E] {n : ℕ}
    (L : TableLevi B E H H' n) (ρ : SmoothRep.{0,u,r} ℂ (GeneralLinear n E))
    {M N : Type g} [Group M] [TopologicalSpace M] [Group N] [TopologicalSpace N]
    (A : ParabolicModel (B.Y.group H).X (M × N))
    {Y : Type r} [AddCommGroup Y] [Module ℂ Y] (θ : Representation ℂ M Y) : Prop :=
  letI := LocalGroup.isNonarchimedean (B.Y.group H)
  let κ := HaarModulus.closedInverseHalfCharacter L.U L.closed L.M L.decomp.levi_le_normalizer
  let α := Langlands.twist A.half.toMonoidHom (θ.comp ((MonoidHom.fst M N).comp A.project))
  let j := fun z : GeneralLinear n E => L.equiv.symm (z,1)
  ∃ (hu : L.U ≤ A.P) (hm : ∀ z, (j z).val ∈ A.P) (p : Y →ₗ[ℂ] ρ), p ≠ 0 ∧
    (∀ w : L.U, (A.project ⟨w,hu w.property⟩).2 = 1) ∧
    (∀ z, (A.project ⟨j z,hm z⟩).2 = 1) ∧
    (∀ (w : L.U) y, p (α ⟨w,hu w.property⟩ y) = p y) ∧
    (∀ z y, ((κ (j z) : ℂˣ) : ℂ) • p (α ⟨j z,hm z⟩ y) = ρ.representation z (p y))

/-- Removal and the maps at count two follow from columns on the target
keys, each equipped at count two with one linear projection. -/
def StarPairEndpointStatement : Prop :=
  ∀ {V : Type t} [Group V] [TopologicalSpace V] {K : Option (Quadratic V)}
    {B : PacketTable.{t,v,k,i,g,max g u r,o} K} {E : Type u} [Field E] (T : LocalFieldData E),
    letI := T.topology
    ∀ {W : Type w} [DecidableEq W] (D : TableJacquetData B E W) (ρ : W) (d : ℕ)
      (c : E ≃+* E) (hc : Continuous c) (hc' : Continuous c.symm)
      (attached : W → ∀ n, SmoothRep.{0,u,max g u r} ℂ (GeneralLinear n E) → Prop),
    D.SegAttached T attached → 0 < D.rank ρ →
    D.SupportGeometry ρ (dualAction (D.rank ρ) c hc hc') →
    ∀ (jac : W → ℕ → Module.End ℕ (TableIrr B →₀ ℕ)), D.Actual jac →
    ∀ (M : TableLabels B W) {J : PacketTable.Transfers.{t,v,k,i,g,max g u r,o,a} B}
      (O : J.Operators) (σ : TableOcc B) (A : Module.End ℕ (TableIrr B →₀ ℕ)),
    (∀ s : TableOcc B, InFamily σ s.key → 2 ≤ (s.param M).count (ρ,d) →
      ∃ C : Column O M A (Multiset.replicate 2 (ρ,d)) s.key,
        (s.param M).count (ρ,d) = 2 →
        ∃ H', ∃ P : TableLevi B E s.code.1 H' (D.rank ρ), D.levi s.code.1 (D.rank ρ) H' = some P ∧
          P.LinearProjection (D.seg ρ d) (O.model C.p) (O.linear.product C.p)) →
    Targets O M σ A ρ d ∧ TableJacquetData.EndpointMaps.{t,v,k,i,g,max u r,o,w,u} D M σ ρ d

end Langlands.Endoscopy.CoTempered

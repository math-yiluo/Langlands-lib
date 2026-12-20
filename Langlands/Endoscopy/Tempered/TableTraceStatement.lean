import Langlands.Endoscopy.Tempered.TableWeakStatement

/-! # From integrated occurrence actions to the two local test maps -/

noncomputable section
namespace Langlands.Endoscopy.Tempered
open Langlands.Endoscopy.Classification HarmonicAnalysis

universe u v w i g r o a f h d p n b t y

/-- A finite-rank trace model on one carrier. The test action preserves each
occurrence, while the pairing operator is specified only on diagonal blocks. -/
structure OccurrenceAction {F : Type f} {J : Type b} [Fintype J]
    {Z : J → Type t} [∀ j, AddCommGroup (Z j)] [∀ j, Module ℂ (Z j)]
    (D : ∀ j, Module.End ℂ (Z j)) (weight : J → ℂ)
    (integrated : ∀ j, F → finiteRankEnd (Z j)) (value : F → ℂ) where
  V : Type y
  [add : AddCommGroup V]
  [mod : Module ℂ V]
  inc : ∀ j, Z j →ₗ[ℂ] V
  proj : ∀ j, V →ₗ[ℂ] Z j
  resolve : ∑ j, inc j ∘ₗ proj j = LinearMap.id
  R : Module.End ℂ V
  diagonal : ∀ j x, proj j (R (inc j x)) = weight j • D j x
  action : F → Module.End ℂ V
  acts : ∀ j f x, action f (inc j x) = inc j ((integrated j f).val x)
  trace : ∀ f, ∃ T : finiteRankEnd V, T.val = R.comp (action f) ∧ FiniteRankEnd.trace T = value f

attribute [instance] OccurrenceAction.add OccurrenceAction.mod

namespace TablePlace

/-- Realize the full operator on a test map by its occurrence actions. -/
abbrev OperatorModel (P : TablePlace.{u,v,w,i,g,r,o,a}) {F : Type f} (C : LocalPair.{f,h} F)
    (φ : SchwartzBruhat P.H → F) :=
  OccurrenceAction.{g,o,max g r,d} (occurrenceMap P.R P.p P.z)
    (fun _ => (↑(P.B.C.kind (P.B.P P.x).group).index : ℂ)⁻¹)
    (fun b f =>
      let c := (P.B.packet P.p.residual).toSupport b
      Character.finiteRankIntegratedAction (P.B.group P.x).haar (P.R.ind P.p c)
        (P.R.adm P.p c) (P.extend (outerAverage P.c f))) (fun f => C.op (φ f))

/-- Realize one connected factor character on its table packet, including
its own index and its label at the Arthur element. -/
abbrev FactorModel {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (P : ECR.Parameter.{u,v,w,i} B.C)
    (π : ECR.Spectrum.PacketAt.{u,v,w,i,g,max g (r+1),o} B.S P)
    (value : B.S.ConnectedTest P.group → ℂ) :=
  OccurrenceAction.{g,o,r,d}
    (fun j : π.Occ => (LinearMap.id : Module.End ℂ ((B.Y.group P.group).model (π.label j))))
    (fun j => (↑(B.C.kind P.group).index : ℂ)⁻¹ *
      π.pairing j (P.family.centralRelations.mkQ (0 + P.sArthur)))
    (fun j f => Character.finiteRankIntegratedAction (B.Y.group P.group).haar
      ((B.Y.group P.group).model (π.label j)).representation (π.label j).property f.val) value

end TablePlace

/-- The operator trace model suffices for auxiliary places. At the
distinguished place use in addition the two ordered factor trace models
and compatibility of the test maps with matching. -/
def TableTraceStatement : Prop :=
  ∀ (P : TablePlace.{u,v,w,i,g,r,o,a}) {F : Type f} (C : LocalPair.{f,h} F)
    (φ : SchwartzBruhat P.H → F), P.OperatorModel.{u,v,w,i,g,r,o,a,f,h,d} C φ →
    P.OperatorTests C φ ∧
    ∀ (ψ : P.pair.Tests → C.target) (pos : P.B.S.ConnectedTest P.pair.split.pos.param.group → ℂ)
      (neg : P.B.S.ConnectedTest P.pair.split.neg.param.group → ℂ),
      TablePlace.FactorModel.{u,v,w,i,g,r,o,p} P.B P.pair.split.pos.param P.pair.posPacket pos →
      TablePlace.FactorModel.{u,v,w,i,g,r,o,n} P.B P.pair.split.neg.param P.pair.negPacket neg →
      (∀ h, C.stable (ψ h) = pos h.1 * neg h.2) →
      (∀ f h, P.pair.Matches (P.extend f) h → C.matchesTest (φ f) (ψ h)) → P.Realizes C

end Langlands.Endoscopy.Tempered

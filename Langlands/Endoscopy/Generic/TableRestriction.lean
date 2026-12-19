import Langlands.Endoscopy.Generic.PrincipalRealization
import Langlands.Endoscopy.Generic.Connected
import Langlands.Endoscopy.Tempered.CliffordRestrictionStatement

/-! # Reading connected characters from a local packet table -/

noncomputable section
namespace Langlands.Endoscopy.Generic
open Langlands.Endoscopy.Classification MeasureTheory HarmonicAnalysis
open scoped Classical

universe u v w i g r o h j b

/-- Branching data for one fibre, with either an invariant test or an invariant
representation in the index-two case. -/
def TableBranching (L : LocalGroup.{g}) (k : ECR.Kind) {J : Type o}
    (p : J → LocalGroup.Irr.{g,r} L)
    {V : Type b} [AddCommGroup V] [Module ℂ V]
    (σ : Representation ℂ L.identity.toSubgroup V)
    (ν : Measure L.identity.toSubgroup) (f : SchwartzBruhat L.identity.toSubgroup) : Prop :=
  let H := L.identity.toSubgroup
  let ρ := fun a => (L.model (p a)).representation
  let τ := fun a => (ρ a).comp H.subtype
  (k ≠ .evenO → Subsingleton J ∧ ∀ a, Nonempty (σ.Equiv (τ a))) ∧
  (k = .evenO → ∃ (ε : L.X) (c : H ≃ₜ* H),
    ε ∉ H ∧ ε * ε = 1 ∧ (∀ x : L.X, x ∈ H ∨ ∃ y : H, x = ε * y) ∧
    (∀ y : H, (y : L.X) * ε = ε * (c y : L.X)) ∧ MeasurePreserving c ν ν ∧
    Function.Injective p ∧
    (∀ a, ∃ t : σ.IntertwiningMap (τ a), t ≠ 0) ∧
    (∀ a, ∃ d, ∃ e : Representation.Equiv (τ a) (τ d), ∀ v, e (ρ a ε v) = -ρ d ε (e v)) ∧
    (Tempered.outerAverage c f = f ∨ Nonempty (σ.Equiv (σ.comp c.toMonoidHom))))

/-- Sum the full characters over each fibre of the connected parametrization
on a test transported into the identity component and extended by zero. -/
def TableRestrictionStatement : Prop :=
  ∀ {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    (B : PacketTable.{u,v,w,i,g,r,o} K) (x : Key K)
    {H : Type h} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
    [T2Space H] [LocallyCompactSpace H] [TotallyDisconnectedSpace H]
    [MeasurableSpace H] [BorelSpace H] (μ : Measure H) [μ.IsHaarMeasure]
    (β : H ≃ₜ* (B.group x).identity.toSubgroup),
    μ.map β = (B.group x).haar.comap ((↑) : (B.group x).identity.toSubgroup → (B.group x).X) →
  ∀ {I : Type j} (res : (B.packet x).Occ → I), Function.Surjective res →
  ∀ {V : I → Type b} [∀ a, AddCommGroup (V a)] [∀ a, Module ℂ (V a)]
    (σ : ∀ a, Representation ℂ H (V a)) (ha : ∀ a, IsAdmissible (σ a)),
    (∀ a, (σ a).IsIrreducible) →
  ∀ f : SchwartzBruhat H,
    (∀ a, TableBranching (B.group x) (B.C.kind (B.P x).group)
      (fun d : {d : (B.packet x).Occ // res d = a} => (B.packet x).label d.val)
      ((σ a).comp β.symm.toMonoidHom) (μ.map β) (Hecke.TestFunction.pullback β.symm.toHomeomorph f)) →
    RestrictsAt (B.packet x) res (tableConnectedTest B x β f)
      (fun a => Character.distribution μ (σ a) (ha a) f)

end Langlands.Endoscopy.Generic

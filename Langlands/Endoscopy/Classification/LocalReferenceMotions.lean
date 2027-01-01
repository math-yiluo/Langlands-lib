import Langlands.Endoscopy.Classification.LocalReferenceTransitions
import Langlands.Endoscopy.Classification.LocalReferenceRow

/-! Generating the reference tests from motions of the connected points. -/

noncomputable section
namespace Langlands.Endoscopy.Classification
open Langlands.GroupScheme HarmonicAnalysis Packet PrincipalCuts PacketTable PacketTable.Orbital
open Hecke.TestFunction SimultaneousTransfer
open scoped Classical PointInstances CategoryTheory.MonObj
set_option autoImplicit false
set_option maxHeartbeats 2200000
universe u v w i g r o a t d

namespace PacketTable.TransferCoordinate
variable {A : TransferCoordinate.{t,t,d}} {X : Type g} [TopologicalSpace X]

def trivialAction (q : SchwartzBruhat X →ₗ[ℂ] A.stable.Q)
    (proj : A.TopProjection) (triv : ∀ σ : A.topGroup, σ.val = 1) : A.TestAction q where
  proj := proj
  move _ := Homeomorph.refl _
  act σ f := by rw [triv σ]; rfl

end PacketTable.TransferCoordinate

variable {W : Type u} [Group W] [TopologicalSpace W]
    {k : Type t} [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k]

namespace PacketTable.Orbital.Charts.ReferenceData
variable {K : Option (Quadratic W)} {B : PacketTable.{u,v,w,i,g,r,o} K}
    {x : Key K} {s : A (B.P x).I} {D : B.Transfers.{u,v,w,i,g,r,o,a}}
    {C : Charts k D (D.choice x s)} (R : C.ReferenceData.{u,v,w,i,g,r,o,a,t,d})

/-- The three test actions are on the ordinary rational coordinates of
the chart. All remaining comparisons are equalities of points. -/
structure Motions where
  T : R.ambient.TestAction (R.coord.connectedClass C.orderedPoints)
  P : R.left.TestAction (R.pos.coord.connectedClass R.pos.chart.group.toHomeomorph)
  N : R.right.TestAction (R.neg.coord.connectedClass R.neg.chart.group.toHomeomorph)
  pos : ∀ α, ∃ σ, ∀ x y, T.move σ (x,y) = (P.move α x,y)
  neg : ∀ β, ∃ σ, ∀ x y, T.move σ (x,y) = (x,N.move β y)
  form :
    (∀ σ, ∃ α β, ∀ x y, T.move σ (x,y) = (P.move α x,N.move β y)) ∨
    (∃ (e : (connected (B.group (D.choice x s).neg.key)).X ≃ₜ
        (connected (B.group (D.choice x s).pos.key)).X)
      (b : R.left.topGroup ≃ R.right.topGroup),
      (∀ α y, P.move α (e y) = e (N.move (b α) y)) ∧
      (∃ τ, ∀ x y, T.move τ (x,y) = (e y,e.symm x)) ∧
      ∀ σ, ∃ α β, ∀ x y, T.move σ (x,y) = (P.move α x,N.move β y) ∨
        T.move σ (x,y) = (e (N.move β y),e.symm (P.move α x)))

def trivialMotions (t : R.ambient.TopProjection) (p : R.left.TopProjection)
    (n : R.right.TopProjection)
    (ht : ∀ σ : R.ambient.topGroup, σ.val = 1)
    (hp : ∀ σ : R.left.topGroup, σ.val = 1)
    (hn : ∀ σ : R.right.topGroup, σ.val = 1) : R.Motions where
  T := TransferCoordinate.trivialAction _ t ht
  P := TransferCoordinate.trivialAction _ p hp
  N := TransferCoordinate.trivialAction _ n hn
  pos _ := ⟨1,fun _ _ => rfl⟩
  neg _ := ⟨1,fun _ _ => rfl⟩
  form := Or.inl fun _ => ⟨1,1,fun _ _ => rfl⟩

namespace Motions
variable {R} (M : R.Motions)

theorem tensor (σ : R.ambient.topGroup)
    (f f' : SchwartzBruhat (connected (B.group (D.choice x s).pos.key)).X)
    (g g' : SchwartzBruhat (connected (B.group (D.choice x s).neg.key)).X)
    (h : ∀ x y, f (M.T.move σ (x,y)).1 * g (M.T.move σ (x,y)).2 = f' x * g' y) :
    σ.val (R.pureClass f g) = R.pureClass f' g' := by
  refine (M.T.act σ (SchwartzBruhat.tensor f g)).symm.trans ?_
  apply congrArg R.productClass
  apply Subtype.ext
  funext z
  exact h z.1 z.2

theorem independent : R.Independent M.P M.N where
  pos α := by
    obtain ⟨σ,hσ⟩ := M.pos α
    refine ⟨σ,fun f g => (M.tensor σ f _ g _ ?_).symm⟩
    intro x y
    rw [hσ]
    rfl
  neg β := by
    obtain ⟨σ,hσ⟩ := M.neg β
    refine ⟨σ,fun f g => (M.tensor σ f _ g _ ?_).symm⟩
    intro x y
    rw [hσ]
    rfl

variable [CharZero k]

include M in
theorem products (ep : B.TrivialEndpoint) : (R.chart ep).ProductTests := by
  rcases M.form with rect | ⟨e,b,comm,⟨τ,swap⟩,sq⟩
  · refine R.rectangular M.P M.N ep M.T.proj M.independent ?_
    intro f g σ
    obtain ⟨α,β,h⟩ := rect σ
    refine ⟨α,β,M.tensor σ f _ g _ ?_⟩
    intro x y
    rw [h]
    rfl
  · refine R.exchange M.P M.N ep M.T.proj M.independent e b comm τ ?_ ?_
    · intro f g
      refine M.tensor τ f _ (pullback e g) _ ?_
      intro x y
      rw [swap]
      change f (e y) * g (e (e.symm x)) = g x * f (e y)
      rw [e.apply_symm_apply, mul_comm]
    · intro f σ
      obtain ⟨α,β,h⟩ := sq σ
      refine ⟨α,β,M.tensor σ f _ (pullback e f) _ ?_⟩
      intro x y
      rcases h x y with h' | h'
      · rw [h']
        rfl
      · rw [h']
        change f (e (M.N.move β y)) * f (e (e.symm (M.P.move α x))) =
          f (M.P.move α x) * f (e (M.N.move β y))
        rw [e.apply_symm_apply, mul_comm]

include M in
theorem atRow (ep : B.TrivialEndpoint) {V : B.Transfers.{u,v,w,i,g,r,o,a}}
    (same : C.atlas.table = V) :
    ∃ Q : Transfers.ReferenceChart.{u,v,w,i,g,r,o,a,t,t,d} V.row x s, Q.ProductTests := by
  subst V
  exact ⟨(R.chart ep).rowChart, (R.chart ep).row_productTests.mpr (M.products ep)⟩

end Motions
end PacketTable.Orbital.Charts.ReferenceData

namespace LocalSystem
variable (L : LocalSystem.{u,v,w,i,g,r,o,a} W) (G : Index (Quadratic W))

theorem rowProducts_of_motions (k : Type t) [Field k] [ValuativeRel k] [TopologicalSpace k]
    [IsNonarchimedeanLocalField k] [CharZero k] (ep : (L.table G.extension).TrivialEndpoint)
    (charts : ∀ x : Key G.extension, x.G.degree ≤ G.degree → x.G.CoTempered x.ψ →
      x.G.Tempered x.ψ → ∀ s, ∃ (D : (L.table G.extension).Transfers.{u,v,w,i,g,r,o,a})
        (C : Charts k D (D.choice x s)) (R : C.ReferenceData.{u,v,w,i,g,r,o,a,t,d}),
        C.atlas.table = L.transfer G.extension ∧ Nonempty R.Motions) :
    L.row.OverlapProducts.{u,v,w,i,g,r,o,a,t,t,d} G := by
  intro x le co ht s
  obtain ⟨_,_,_,same,⟨M⟩⟩ := charts x le co ht s
  exact M.atRow ep same

end LocalSystem
end Langlands.Endoscopy.Classification

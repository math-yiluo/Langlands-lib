import Langlands.Representation.CuspidalInduction.LiftJoins
import Langlands.Representation.CuspidalInduction.ZeroSupport

/-! A lifted walk has the same sample points and support test.
Lift the two outer factors of a switch, solving for the middle element. -/

noncomputable section
namespace CuspidalInduction.Cover
open Langlands Filter Topology
open scoped NNReal
variable {G E T : Type*} [Group G] [TopologicalSpace G] [Group E] [TopologicalSpace E]
    {q : E →* G}
variable {K : T → Subgroup G} {j : SectionAt q K} {P : Prop}

variable [MulAction G T] {A : T → Subgroup G} {B : T → Subgroup E}
    {F : FlatModel A} {R : FlatModel B} {U Q : Subgroup G} {W V : Subgroup E}
    {x : T} {seg : T → T → Set T} {S : Set T}

theorem lift_route (stable : ∀ g : G, ∀ z, ∃ t, MovesGroup g (K z) (K t))
    (atK : ∀ z, Lifts j P (A z) (B z)) (u : Lifts j True U W)
    (D : F.Route x U Q) (normal opposite : ℕ → Subgroup E)
    (n : ∀ i, Lifts j True (D.normal i) (normal i))
    (m : ∀ i, Lifts j True (D.opposite i) (opposite i))
    (inside : ∀ i, D.pt i ∈ R.pts)
    (along : ∀ i, Nonempty (R.Direction (inside i) (inside (i+1)) W V))
    (cross : ∀ i, Nonempty (R.Direction (inside i) (inside (i+1)) (normal i) (opposite i)))
    (geo : D.Geometry seg S) :
    letI := MulAction.compHom T q
    ∃ C : R.Route x W V, C.Geometry seg S := by
  let _ := MulAction.compHom T q
  have exhaust : ∀ g ∈ W, ∃ i, g ∈ B (D.pt i) := by
    intro g hg
    obtain ⟨i,hi⟩ := D.exhaust _ (u.proj hg)
    exact ⟨i,u.enter (atK _) hg hi⟩
  let C : R.Route x W V := {
    pt := D.pt
    inside := inside
    initial := (atK _).eq (atK _) D.initial
    step := fun i => Classical.choice (along i)
    normal := normal
    opposite := opposite
    transverse := fun i => Classical.choice (cross i)
    exhaust := exhaust }
  refine ⟨C,?_⟩
  intro i e he old segment
  have a := (n i).inter (atK (D.pt (i+1)))
  have b := (m i).inter (atK (D.pt i))
  apply a.switch b stable
  exact geo i _ (a.proj he) (fun low => old ⟨he.1,(n i).enter (atK _) he.1 low.2⟩) segment

end CuspidalInduction.Cover

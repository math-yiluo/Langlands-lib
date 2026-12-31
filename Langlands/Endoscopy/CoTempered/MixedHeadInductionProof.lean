import Langlands.Endoscopy.CoTempered.MixedHeadInduction
import Langlands.Endoscopy.Classification.ResidualTwists

/-! # Determinant compatibility of the two operations in the mixed comparison -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered
open Langlands.Endoscopy.Classification Packet ECR
open scoped Classical
universe u v w i g r o a b l
namespace MixedHead
section
variable {C : Catalog.{u,v,w}} {S : Spectrum.{u,v,w,g,r} C} {G H : C.G}

/-- The packet actions can supply different witnesses for the determinant twist.
Their permutations agree after transport, by independence on full tests. -/
private theorem diagonal_twist (e : G = H) (s : S.DetTwist G) (t : S.DetTwist H)
    (hc : S.ComponentTests H) (hi : LinearIndependent ℂ (S.theta H)) :
    s.Commutes t (fun π => Finsupp.single (cast (congrArg S.Irr e) π) 1) := by
  subst G
  intro π
  have ht : s.twist π = t.twist π := by
    apply hi.injective
    funext f
    obtain ⟨f₀, f₁, h₀, h₁, add⟩ := hc.split 0 f
    rw [add (s.twist π), add (t.twist π), s.trace π _ _ h₀, s.trace π _ _ h₁,
      t.trace π _ _ h₀, t.trace π _ _ h₁]
  simp only [cast_eq, Finsupp.mapDomain_single, ht]

private theorem trivial_action {P : Parameter.{u,v,w,i} C} (L : S.PacketAt.{u,v,w,i,g,r,o} P)
    (hc : S.ComponentTests P.group) (hk : C.kind P.group ≠ .evenO)
    (hd : ∀ x, P.family.det x = 0) : ∃ s : S.DetTwist P.group, Nonempty (s.PacketAction L) := by
  let s : S.DetTwist P.group := {
    twist := Equiv.refl _
    involutive := fun _ => rfl
    trace := by
      intro π d f hf
      change S.theta _ π f = _
      by_cases h : d = 0
      · simp [h]
      have hz : ∀ x, f.val x = 0 := fun x => hf x (by
        simp [Spectrum.component, S.connected _ hk x, Ne.symm h])
      have e := hc.add f f f (fun x => by rw [hz, add_zero]) π
      have hzero := add_left_cancel (e.symm.trans (add_zero _).symm)
      rw [hzero, mul_zero] }
  exact ⟨s, ⟨⟨Equiv.refl _, fun _ => rfl, fun j x => by simp [hd]⟩⟩⟩
end

variable {W : Type u} [Group W] [TopologicalSpace W] {K : Option (Quadratic W)}
    {B : PacketTable.{u,v,w,i,g,r,o} K} {x : Key K}

private theorem action_of_determinant (h : Determinant B x) :
    ∃ s : B.S.DetTwist (B.P x).group, Nonempty (B.Action x s) := by
  rcases h with h | ⟨hk, hd⟩
  · exact h
  · exact trivial_action (B.packet x) (B.splitComponentTests x) hk hd
end MixedHead

open MixedHead in
theorem mixedHeadInduction : MixedHeadInductionStatement.{u,v,w,i,g,r,o,a,b,l} := by
  intro descent transfer kernel W _ _ K B D x y z Z M b U F hu px tx pz tz hx hz R
  have hc := B.splitComponentTests y
  have hi := localIndependence.2 B y
  have he (e : B.C.kind (B.P y).group = .evenO) :
      Nonempty (B.S.TwistComparison (B.packet x) (B.packet y) F.character) ∧
      Nonempty (B.S.TwistComparison (B.packet z) (B.packet y) (diagonal y z R.same)) := by
    obtain ⟨ax, ay, az⟩ := R.actions e
    obtain ⟨s, ⟨sx⟩⟩ := action_of_determinant ax
    obtain ⟨t, ⟨ty⟩⟩ := action_of_determinant ay
    obtain ⟨u, ⟨uz⟩⟩ := action_of_determinant az
    exact ⟨⟨⟨hc, s, t, sx, ty, R.J.det_commutes s t hc hi⟩⟩,
      ⟨⟨hc, u, t, uz, ty, diagonal_twist R.same u t hc hi⟩⟩⟩
  obtain ⟨Q, hq, hcq, hgq⟩ := descent transfer kernel D R.J R.same U hu px tx pz tz hx hz
    R.principal R.descent
    (fun e => Classical.choice (he e).1) (fun e => Classical.choice (he e).2)
  refine ⟨Q, hq, hcq, hgq, ?_, ?_⟩
  · rw [hq]
    exact hu.old
  · rw [hq]
    exact hu.drop

end Langlands.Endoscopy.CoTempered

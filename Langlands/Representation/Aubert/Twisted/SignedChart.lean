import Langlands.Representation.Aubert.Twisted.TerminalChart

/-! # Lifting a comparison with a component sign -/

noncomputable section
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1300000
open CategoryTheory
universe u v

namespace Langlands.Aubert.Twisted

/-- The same orientation factor corrects a square in either direction. -/
theorem orientationSign_mul_self {ι : Type*} [LinearOrder ι] (a : Equiv.Perm ι) (s : Finset ι) :
    orientationSign a s * orientationSign a s = 1 := by
  rw [orientationSign, ← mul_pow, neg_mul_neg, one_mul, one_pow]

namespace IndexTwo
variable {G X : Type u} [Group G] {H : Subgroup G} (D : IndexTwo H) (z : ℂ)

/-- For a sign, choose the character taking that value on the outside coset. -/
def signCharacter : G →* ℂˣ := if z = 1 then 1 else D.character

theorem signCharacter_mem {g : G} (hg : g ∈ H) : D.signCharacter z g = 1 := by
  unfold signCharacter
  split
  · rfl
  · exact D.character_of_mem hg

theorem signCharacter_outside (hz : z * z = 1) : (D.signCharacter z D.ε : ℂ) = z := by
  rcases mul_self_eq_one_iff.mp hz with h | h
  · subst z
    simp [signCharacter]
  · subst z
    have hn : (-1 : ℂ) ≠ 1 := by norm_num
    simp [signCharacter, hn, D.character_of_not_mem D.not_mem]

variable [TopologicalSpace G] (ho : IsOpen (H : Set G))

include ho in
theorem signCharacter_open : IsOpen ((D.signCharacter z).ker : Set G) := by
  unfold signCharacter
  split
  · simp
  · exact D.open_character ho

/-- The identity character for the positive sign and the quotient character for
 the negative sign, acting on smooth representations. -/
abbrev signTwist := SmoothRep.twistFunctor.{0,u,v} (D.signCharacter z) (D.signCharacter_open z ho)

variable [Group X] [TopologicalSpace X] (e : X ≃ₜ* H) (hz : z * z = 1)
    {A B : SmoothRep.{0,u,v} ℂ G}
    (j : (chartRestriction e).obj A ≅ (chartRestriction e).obj B)
    (hj : ∀ x : A, B.representation D.ε (SmoothRep.hom j.hom x) =
      z • SmoothRep.hom j.hom (A.representation D.ε x))

include ho hz hj in
private theorem signed_intertwining (g : G) (x : A) :
    SmoothRep.hom j.hom (A.representation g x) =
      ((D.signTwist z ho).obj B).representation g (SmoothRep.hom j.hom x) := by
  refine D.intertwines_of_component (ρ := A.representation)
    (σ := ((D.signTwist z ho).obj B).representation) (SmoothRep.hom j.hom).toLinearMap
    ?_ ?_ g x
  · intro y w
    change SmoothRep.hom j.hom (A.representation y w) =
      (D.signCharacter z y : ℂ) • B.representation y (SmoothRep.hom j.hom w)
    rw [D.signCharacter_mem z y.property, Units.val_one, one_smul]
    obtain ⟨t,rfl⟩ := e.surjective y
    exact Representation.IntertwiningMap.isIntertwining _ _ (SmoothRep.hom j.hom) t w
  · intro w
    change SmoothRep.hom j.hom (A.representation D.ε w) =
      (D.signCharacter z D.ε : ℂ) • B.representation D.ε (SmoothRep.hom j.hom w)
    have ha (b : B) : b = z • z • b := by rw [smul_smul, hz, one_smul]
    rw [D.signCharacter_outside z hz, hj]
    exact ha _

/-- Lift the actual comparison on a connected chart, with the component sign
absorbed by a character on the full target. -/
def signedChartLift (hz : z * z = 1)
    (hj : ∀ x : A, B.representation D.ε (SmoothRep.hom j.hom x) =
      z • SmoothRep.hom j.hom (A.representation D.ε x)) : A ≅ (D.signTwist z ho).obj B :=
  SmoothRep.mkIso {
    toIntertwiningMap := ⟨(SmoothRep.hom j.hom).toLinearMap, fun g => LinearMap.ext
      (D.signed_intertwining z ho e hz j hj g)⟩
    invFun := (SmoothRep.equivOfIso j).symm
    left_inv := (SmoothRep.equivOfIso j).left_inv
    right_inv := (SmoothRep.equivOfIso j).right_inv }

theorem signedChartLift_apply (x : A) :
    SmoothRep.hom (D.signedChartLift z ho e j hz hj).hom x = SmoothRep.hom j.hom x := rfl

/-- Every commuting square on the chart with full vertical maps lifts with
those same maps on vectors. -/
theorem signedChartLift_natural {A' B' : SmoothRep.{0,u,v} ℂ G}
    (j' : (chartRestriction e).obj A' ≅ (chartRestriction e).obj B')
    (hj' : ∀ x : A', B'.representation D.ε (SmoothRep.hom j'.hom x) =
      z • SmoothRep.hom j'.hom (A'.representation D.ε x))
    (f : A ⟶ A') (g : B ⟶ B')
    (h : (chartRestriction e).map f ≫ j'.hom = j.hom ≫ (chartRestriction e).map g) :
    f ≫ (D.signedChartLift z ho e j' hz hj').hom =
      (D.signedChartLift z ho e j hz hj).hom ≫ (D.signTwist z ho).map g := by
  apply ObjectProperty.hom_ext
  apply Rep.hom_ext
  refine DFunLike.ext _ _ fun x => ?_
  exact congrArg (fun a : (chartRestriction e).obj A ⟶ (chartRestriction e).obj B' =>
    SmoothRep.hom a x) h

end IndexTwo
end Langlands.Aubert.Twisted

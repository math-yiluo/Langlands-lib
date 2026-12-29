import Langlands.Endoscopy.CoTempered.FlagChain
import Langlands.Endoscopy.CoTempered.FlagImaginary
import Langlands.Endoscopy.GenericIntertwining.ConjugateComparison

/-! # Transport of one meromorphic family along a chain of flags -/

noncomputable section
namespace Langlands.Endoscopy.CoTempered.MainDiagram
open GenericIntertwining Mixed Filter _root_.Topology MeasureTheory
universe g r
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 700000

variable {G : Type g} [Group G] [TopologicalSpace G] [LocallyCompactSpace G]
  [NonarchimedeanGroup G] {K : OpenSubgroup G} {b : ℕ+} {k : ℕ}

namespace FlagLiftProducts
variable {D E F : Parabolic G} {V : Type r} [AddCommGroup V] [Module ℂ V]
  {π : Parameters b k → Representation ℂ D.M V}
  {σ : Parameters b k → Representation ℂ E.M V}
  {τ : Parameters b k → Representation ℂ F.M V}
  (a : Lift D E) (c : Lift E F)
  (ha : ∀ p, σ p = a.act (π p)) (hc : ∀ p, τ p = c.act (σ p))
  (J : ∀ p, SameLeviFamily D.M (π p))

/-- The literal lift of a two-step path. -/
def join : Lift D F := ⟨c.rep * a.rep, fun x => by
  rw [a.carries, c.carries, mul_inv_rev]; simp only [mul_assoc]⟩

omit [LocallyCompactSpace G] in
include ha hc in
theorem join_act (p : Parameters b k) : τ p = (join a c).act (π p) := by
  rw [hc, ha]
  exact ((literal (a := a) (b := c) (w := join a c) rfl).act (π p)).symm

section
variable {Λ : Type*} {π₁ : Λ → Representation ℂ D.M V} {σ₁ : Λ → Representation ℂ E.M V}

private theorem cancel {ρ : Representation ℂ D.M V} {ρ' : Representation ℂ E.M V}
    (h : ρ' = a.act ρ) (R : SameLeviFamily E.M (a.act ρ)) :
    transported h (h.symm ▸ R) = R := by
  subst ρ'
  rfl

/-- Use the one source family in the coordinates of the intermediate flag. -/
def along (ha : ∀ p, σ₁ p = a.act (π₁ p)) (J : ∀ p, SameLeviFamily D.M (π₁ p)) (p : Λ) :
    SameLeviFamily E.M (σ₁ p) := (ha p).symm ▸ a.conjFamily J p

theorem along_conjugates (ha : ∀ p, σ₁ p = a.act (π₁ p)) (J : ∀ p, SameLeviFamily D.M (π₁ p)) (p : Λ) :
    SameLeviFamily.Conjugates a (J p) (transported (ha p) (along a ha J p)) := by
  rw [show transported (ha p) (along a ha J p) = a.conjFamily J p from cancel a (ha p) _]
  exact fun _ _ _ _ h₁ h₂ => a.left_comp_eq_conjFamily_comp J p h₁ h₂

end

/-- Only two parabolics at the intermediate vertex are needed for the
next arrow. Their preimages are exactly the two successive pullbacks. -/
theorem along_meromorphic {S : Set (LeviParabolic D.M)} (hk : a.rep ∈ K)
    (hJ : SameLeviFamily.MeromorphicOn K.toSubgroup S π J)
    (h₁ : a.pullback ∈ S) (h₂ : (join a c).pullback ∈ S) :
    SameLeviFamily.MeromorphicOn K.toSubgroup {E.toLevi,c.pullback} σ (along a ha J) := by
  have e : σ = fun p => a.act (π p) := funext ha
  subst σ
  have h : along a ha J = a.conjFamily J := by funext p; rfl
  rw [h]
  apply SameLeviFamily.MeromorphicOn.conj hk _ hJ
  intro Q hQ
  rcases Set.mem_insert_iff.mp hQ with rfl | hQ
  · exact ⟨_, h₁, a.transports_pullback⟩
  · obtain rfl := Set.mem_singleton_iff.mp hQ
    exact ⟨_, h₂, (literal (a := a) (b := c) (w := join a c) rfl).transports_pullback⟩

namespace Arrow
variable {A B C : Inducing.{g,r} G} {X : Vertex V A} {Y : Vertex V B} {Z : Vertex V C}
  (u : Arrow X Y) (v : Arrow Y Z)

/-- The value at the next vertex, transported along this arrow. -/
def nextFamily : SameLeviFamily Y.D.M Y.π :=
  along (π₁ := fun _ : Unit => X.π) (σ₁ := fun _ => Y.π) u.a (fun _ => u.act) (fun _ => u.R) ()

/-- At an intermediate flag computed by transport, the conjugation test
is automatic. Only multiplicativity at the source is used. -/
theorem tests_of_along (hv : v.R = u.nextFamily)
    {S : Set (LeviParabolic X.D.M)} (hm : u.R.MultiplicativeOn S)
    (h₀ : X.D.toLevi ∈ S) (h₁ : u.a.pullback ∈ S) (h₂ : (join u.a v.a).pullback ∈ S) :
    u.Tests v := by
  apply u.tests_of_flags v hm h₀ h₁ h₂
  rw [hv]
  exact along_conjugates (π₁ := fun _ : Unit => X.π) (σ₁ := fun _ => Y.π)
    u.a (fun _ => u.act) (fun _ => u.R) ()

end Arrow
end FlagLiftProducts

namespace Series.IntegralData
variable {A B : Series.{g,r,0} (Parameters b k) K}
  {I : A.IntegralData B} {J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p)}
  {κ : Parameters b k → ℂ}

/-- The initial integral and its factorization for one fixed family and one
specified left-translation factor. No meromorphic continuation is part of this test. -/
structure Entry (I : A.IntegralData B) (J : ∀ p, SameLeviFamily A.D.M (A.mixedRep p))
    (κ : Parameters b k → ℂ) where
  c : Parameters b k → ℂ
  closed : IsClosed (A.D.M : Set G)
  [meas : MeasurableSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]
  [borel : BorelSpace (WeylQuotient A.D.N I.change.w.pullback.N 1)]
  μ : Measure (WeylQuotient A.D.N I.change.w.pullback.N 1)
  integral : ∀ᶠ p in 𝓝 I.x, ∀ h : A.χ p ∈ I.Ω,
    (I.J ⟨A.χ p,h⟩).MatchesMeasure μ (I.scalar ⟨_,h⟩) (κ p) (c p) (J p)

def Entry.chamber (E : I.Entry J κ) (hk : AnalyticOnNhd ℂ κ Set.univ)
    {S : Set (LeviParabolic A.D.M)} (hJ : SameLeviFamily.MeromorphicOn K.toSubgroup S A.mixedRep J)
    (hs : A.D.toLevi ∈ S) (ht : I.change.w.pullback ∈ S) : I.Chamber where
  S := S
  source := hs
  target := ht
  J := J
  meromorphic := hJ
  κ := κ
  entire := hk
  c := E.c
  closed := E.closed
  meas := E.meas
  borel := E.borel
  μ := E.μ
  integral := E.integral

end Series.IntegralData
end Langlands.Endoscopy.CoTempered.MainDiagram

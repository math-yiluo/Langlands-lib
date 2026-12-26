import Langlands.Endoscopy.Transfer.SpectralCriterion
import Langlands.Endoscopy.Transfer.MatchingProof
import Langlands.Endoscopy.Transfer.SphericalProof
import Langlands.Endoscopy.SimultaneousTransfer.TransferDescent

/-! # Proof of the spherical spectral criterion on orbital-integral quotients -/

noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.Transfer.Spherical
open Langlands.GroupScheme SimultaneousTransfer HarmonicAnalysis Hecke
open scoped SimultaneousTransfer.PointInstances
universe u v w

section
variable {X Y C : Type*} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup C] [Module ℂ C]
  (l r : X →ₗ[ℂ] ℂ) (a : Y →ₗ[ℂ] ℂ) (i : X →ₗ[ℂ] C) (j : Y →ₗ[ℂ] C)

/-- Three linear forms factor through one functional on `C`, along a surjection `j` and a
map `i`, exactly when they agree on every pair with equal image. -/
private theorem factorThrough (hj : Function.Surjective j) :
    (∃ e : C →ₗ[ℂ] ℂ, a = e.comp j ∧ l = e.comp i ∧ r = e.comp i) ↔
      ∀ h k, i h = j k → l h = a k ∧ r h = a k := by
  constructor
  · rintro ⟨e, rfl, rfl, rfl⟩ h k he
    simp only [LinearMap.comp_apply, he, and_self]
  · intro eq
    obtain ⟨s, hs⟩ := j.exists_rightInverse_of_surjective (LinearMap.range_eq_top.mpr hj)
    have js (x : C) : j (s x) = x := LinearMap.congr_fun hs x
    have lift (h : X) := eq h (s (i h)) (js _).symm
    refine ⟨a.comp s, ?_, LinearMap.ext fun h => (lift h).1, LinearMap.ext fun h => (lift h).2⟩
    apply LinearMap.ext
    intro k
    have hz := (eq 0 (k - s (j k)) (by rw [map_zero, map_sub, js, sub_self])).1
    rw [map_zero, map_sub] at hz
    exact sub_eq_zero.mp hz.symm

/-- The same factorization, tested through a prescribed linear lift `b` of `i` along `j`. -/
private theorem factorThroughLift (hj : Function.Surjective j) (b : X →ₗ[ℂ] Y)
    (hb : ∀ h, j (b h) = i h) :
    (∃ e : C →ₗ[ℂ] ℂ, a = e.comp j ∧ l = e.comp i ∧ r = e.comp i) ↔
      (∀ k, j k = 0 → a k = 0) ∧ l = a.comp b ∧ r = a.comp b := by
  rw [factorThrough l r a i j hj]
  constructor
  · intro eq
    have lift (h : X) := eq h (b h) (hb h).symm
    refine ⟨fun k hk => ?_, LinearMap.ext fun h => (lift h).1, LinearMap.ext fun h => (lift h).2⟩
    exact (eq 0 k ((map_zero i).trans hk.symm)).1.symm.trans (map_zero l)
  · rintro ⟨ker, rfl, rfl⟩ h k he
    have hz := ker (b h - k) (by rw [map_sub, hb, he, sub_self])
    rw [map_sub, sub_eq_zero] at hz
    exact ⟨hz, hz⟩
end

/-- Under geometric transfer and determination, equality of all matching rows is
equality of the transferred class with the stable class. -/
private theorem quotientCriterion {P Q : Tests.{u,u}} (m : Matching P Q)
    (T : P.Q →ₗ[ℂ] Q.Q) (ht : m.IsTransfer T) (hd : m.Determines)
    (f : P.Test) (g : Q.Test) :
    (∀ p : m.regular, Q.orbital p.val g = m.row p f) ↔ T (P.classOf f) = Q.classOf g := by
  constructor
  · intro h
    exact hd.eq_of_eval_eq fun p => (ht f p).trans (h p).symm
  · intro h p
    exact (congrArg (Q.eval p.val) h.symm).trans (ht f p)

/-- The criterion follows from the raw and normalized matching comparison and the
spherical unit formula, for any separating family on the stable orbital quotient. -/
theorem spectralCriterionOfMatching (conversion : MatchingStatement.{u})
    (tests : SphericalTestsStatement.{u}) : SpectralCriterionStatement.{u,v,w} := by
  intro F _ _ _ _ _ G H J _ _ _ _ _ _ _ _ α θ φ N D E S B meas hc kc R T ht hd
    Z d separates U V A r _ C _ _ i j hj
  let P := D.tests hc
  let Q := S.tests kc
  have matchClass (f : P.Test) (g : Q.Test) :
      Matches B f g ↔ T (P.classOf f) = Q.classOf g :=
    (((conversion G H J α θ φ N D E S B meas).2.2 hc kc R).2.1 f g).trans
      (quotientCriterion (B.matching hc kc R) T ht hd f g)
  have matchDist (f : P.Test) (g : Q.Test) :
      Matches B f g ↔ ∀ z, d z (T (P.classOf f)) = d z (Q.classOf g) := by
    rw [matchClass]
    refine ⟨fun eq z => congrArg (d z) eq, fun h => sub_eq_zero.mp (separates _ ?_)⟩
    intro z
    rw [map_sub, h, sub_self]
  have unit := ((tests.2 H J θ φ E S V).2.2.2 A).1
  have commute (z : Z) :
      Commutes (P := P) (Q := Q) T U.test r A.left i.toLinearMap j.toLinearMap (d z) ↔
        ∀ h k, i h = j k → d z (T (P.classOf (U.test h))) = d z (Q.classOf (A.left k)) ∧
          d z (T (P.classOf (r h))) = d z (Q.classOf (A.left k)) :=
    factorThrough (restrict P U.test ((d z).comp T)) (restrict P r ((d z).comp T))
      (restrict Q A.left (d z)) i.toLinearMap j.toLinearMap hj
  refine ⟨matchClass, matchDist, ?_, ?_, ?_⟩
  · exact (congrArg (Matches B (U.test 1)) unit.symm).to_iff.trans (matchDist _ _)
  · constructor
    · intro h
      refine ⟨fun x y he => (h x y he).1, fun z => (commute z).mpr ?_⟩
      intro x y he
      exact ⟨(matchDist _ _).mp (h x y he).2.1 z, (matchDist _ _).mp (h x y he).2.2 z⟩
    · rintro ⟨actions, h⟩ x y he
      have eq (z : Z) := (commute z).mp (h z) x y he
      exact ⟨actions x y he, (matchDist _ _).mpr fun z => (eq z).1,
        (matchDist _ _).mpr fun z => (eq z).2⟩
  · intro b hb e
    exact factorThroughLift (restrict P U.test (e.comp T)) (restrict P r (e.comp T))
      (restrict Q A.left e) i.toLinearMap j.toLinearMap hj b hb

/-- The spherical spectral criterion on orbital-integral quotients. -/
theorem spectralCriterion : SpectralCriterionStatement.{u,v,w} :=
  spectralCriterionOfMatching Langlands.Endoscopy.Transfer.matching sphericalTests

end Langlands.Endoscopy.Transfer.Spherical

import Langlands.Endoscopy.SimultaneousTransfer.NormalizerSolutions
import Langlands.Endoscopy.SimultaneousTransfer.NormalizerVolume
import Langlands.Endoscopy.SimultaneousTransfer.CuspidalLeviRows

/-! # Weyl stability of the domain of elliptic matches on a representative Levi -/
noncomputable section
universe u v w
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme HarmonicAnalysis
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 100000

variable {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] (R : RowLaws.{u})

namespace LocalMatching.Automorphisms
variable {X M : SourceSpace F} {Y : StableSpace F} {A : LocalMatching M Y}
  (D : A.Automorphisms.{u,v}) (L : SourceLevi X M) (lifts : D.Lifts L)

/-- The normalized auxiliary chart change associated to a pair automorphism. -/
def change (g : D.R) : Y.Change Y where
  C := (D.action.symmetry g).C
  I := D.action.chart g
  aligned := (D.action.symmetry g).aligned

theorem rowChange {g : D.R} {n : L.rationalNormalizer}
    (hs : D.action.source g = L.normalizerIso n) (ht : D.action.scalar g = (X.D.ω n.val)⁻¹) :
    L.RowChange n A A (D.change g) := by
  have ha : (L.normalizerIso n).Aligns (D.action.chart g) A.N A.N := hs ▸ D.action.align g
  refine ⟨ha, ?_, fun q y hy _ => L.regularVolume_match n A A _ ha (D.action.volumes g) q y hy⟩
  intro x y h
  have move : D.action.Moves g x y := by
    unfold TransitionAction.Moves
    rw [hs]
    exact h
  rw [← ht]
  exact D.action.factor move

theorem solves_iff (coh : X.D.Coherent) (g : D.R) (x : M.tests.Q) (y : Y.tests.Q) :
    A.rows.Solves x y ↔ A.rows.Solves (L.weylAction coh (D.weyl L lifts g) x)
      (D.action.stableAction D.matched R.toDescentLaws g y) := by
  obtain ⟨n, hs, ht⟩ := lifts g
  rw [D.weyl_of_source L lifts hs]
  exact (D.rowChange L hs ht).solves_iff R coh x y

end LocalMatching.Automorphisms

namespace LocalFamily.Transitions
variable {Z H : LocalFamily.{u,w} F} (D : Z.Transitions.{u,v,w}) (s : Z.X.D.Coherent)
  {p : Z.Proper} {G : D.family.Grading}

include R in
/-- Every Weyl element in the image of a pair stabilizer preserves solvability. -/
theorem solution_of_mem (i : Z.pairFiber p) {k : (Z.sourceLevi p).Weyl}
    (hk : k ∈ (D.lowerWeyl p i.val i.property).range) {x : (Z.M p).tests.Q}
    {y : (Z.Y i.val).tests.Q} (h : (Z.lower p i.val i.property).rows.Solves x y) :
    ∃ b, (Z.lower p i.val i.property).rows.Solves ((Z.sourceLevi p).weylAction s k x) b := by
  obtain ⟨g, rfl⟩ := hk
  exact ⟨_, ((D.lower p i.val i.property).solves_iff R _ (D.lifts p i.val i.property) s g x y).mp h⟩

namespace LeviCosets
variable {D R s} (C : D.LeviCosets R s G p H)

/-- Coset coverage tests the original domain by all Weyl translates in all pair coordinates. -/
theorem domain_iff (hc : C.SolutionComparison R) (x : H.X.tests.Q) :
    x ∈ H.transferDomain ↔ ∀ i : Z.pairFiber p, ∀ k : (Z.sourceLevi p).Weyl,
      ∃ b, (Z.lower p i.val i.property).rows.Solves
        ((Z.sourceLevi p).weylAction s k (C.source.symm x)) b := by
  constructor
  · intro hx i k
    obtain ⟨e, he, hk⟩ := C.cosets i k
    subst i
    obtain ⟨y, hy⟩ := hx e
    have h := D.solution_of_mem R s (C.orbit e) hk ((hc e x y).mp hy)
    rw [← LinearEquiv.mul_apply, ← map_mul, inv_mul_cancel_right] at h
    exact h
  · intro h e
    obtain ⟨b, hb⟩ := h (C.orbit e) (C.rep e)
    refine ⟨(C.align e).symm b, (hc e x _).mpr ?_⟩
    rw [LinearEquiv.apply_symm_apply]
    exact hb

theorem weyl_domain (hc : C.SolutionComparison R) (k : (Z.sourceLevi p).Weyl)
    {x : H.X.tests.Q} (hx : x ∈ H.transferDomain) :
    weylOn s p H C.source k x ∈ H.transferDomain := by
  apply (C.domain_iff hc _).mpr
  intro i w
  let W := (Z.sourceLevi p).weylAction s
  change ∃ b, (Z.lower p i.val i.property).rows.Solves
    (W w (C.source.symm (C.source (W k (C.source.symm x))))) b
  rw [LinearEquiv.symm_apply_apply, ← LinearEquiv.mul_apply, ← map_mul]
  exact (C.domain_iff hc x).mp hx i (w * k)

theorem stableDomain (hc : C.SolutionComparison R) (ok : D.family.Compatible) :
    (C.rows ok).StableDomain := by
  rintro x _ hx _ ⟨k, rfl⟩
  exact C.weyl_domain hc k hx

end LeviCosets
end LocalFamily.Transitions
end Langlands.Endoscopy.SimultaneousTransfer

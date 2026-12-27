import Langlands.Endoscopy.MW.LeviRelevance
import Langlands.Endoscopy.TwistedTransferFactor.StabilizerProof
import Langlands.Endoscopy.TwistedTransferFactor.SetupProof
import Langlands.Endoscopy.SimultaneousTransfer.NormFixed
import Langlands.Endoscopy.SimultaneousTransfer.TransitionCompatibility
import Langlands.Endoscopy.SimultaneousTransfer.LeviSemisimpleDescent
import Langlands.Endoscopy.SimultaneousTransfer.TowerSeparation

/-! # Rational correspondences and their auxiliary lifts -/
noncomputable section
open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme TwistedTransferFactor
open scoped PointInstances
open private conj_at_origin from Langlands.Endoscopy.SimultaneousTransfer.NormClass
open private LeviDescent.regularOfConj from Langlands.Endoscopy.SimultaneousTransfer.LeviClassDescent

universe u
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 50000
set_option synthInstance.maxHeartbeats 20000

variable {F : Type u} [Field F] [CharZero F]

section Model
variable {G H : GroupScheme (Spec (CommRingCat.of F))} [IsAffineHom G.X.hom] [IsAffineHom H.X.hom]
  {α : G ≅ G} {θ : H ≅ H}

/-- On a norm chart, an abelian full point stabilizer at a toral parameter
already gives the regular centralizer model. -/
theorem NormChart.model_of_commutative [IsAlgClosed F] (N : NormChart α θ)
    (t : rationalPoints N.P.torus.toGrp)
    (h : IsMulCommutative ((rationalTwist α).centralizer (N.sourceT t * N.e))) :
    Nonempty (RegularModel α (N.sourceT t * N.e)) := by
  apply N.regular_of_fixed t
  intro g hg
  have hm : g ∈ (rationalTwist α).centralizer (N.sourceT t * N.e) := by
    have e := conj_at_origin α (N.sourceT t * N.e) g 1
    rw [one_mul, mul_one, hg, inv_mul_cancel, one_mul] at e
    exact e
  obtain ⟨s, hs, _⟩ := ((toral_stabilizer α N.P N.e N.a N.pinned t).mp h g).mp hm
  exact ⟨s, hs⟩

private theorem NormChart.model_of_conj [IsAlgClosed F] (N : NormChart α θ)
    (t : rationalPoints N.P.torus.toGrp) (x p : rationalPoints G)
    (hx : (rationalTwist α).conj x (N.sourceT t * N.e) = p)
    (hc : IsMulCommutative ((rationalTwist α).centralizer p)) :
    Nonempty (RegularModel α (N.sourceT t * N.e)) := by
  subst p
  have h := commutative_conj _ _ x⁻¹ hc
  rw [TwistedSpace.conj_inv_conj] at h
  exact N.model_of_commutative t h

/-- An MW pair gives a model of the full centralizer over the base field. -/
theorem NormData.model_of_D [LocallyOfFiniteType G.X.hom] (N : NormData α θ)
    {δ : rationalPoints H} {p : rationalPoints G} (h : MW.LeviNorm.D N.chart δ p) :
    Nonempty (RegularModel α p) := by
  have hr : N.Related δ p := h.1
  obtain ⟨t, x, _, hx, _⟩ := hr
  obtain ⟨m⟩ := N.chart.model_of_conj t x _ hx h.2.2
  apply LeviDescent.regularOfConj (α := α) (q := p) (x := x) m
  rw [rationalExtend_eq_baseChangeBasePoint]
  exact hx

end Model

variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {X : SourceSpace F} {Y V : StableSpace F}

namespace LocalMatching
variable (A : LocalMatching X Y)

/-- Rational MW pairs downstairs, before choosing auxiliary points. -/
abbrev RationalPairs := {z : rationalPoints Y.H × rationalPoints X.G //
  MW.LeviNorm.D A.N.chart z.1 z.2}

/-- Forget the auxiliary lift, retaining the rational source representative. -/
def projectPair (x : A.N.Pairs Y.E) : A.RationalPairs :=
  ⟨(Y.E.project x.val.1.val, x.val.2), A.correspondence x.property⟩

theorem locus_iff (δ : Regular Y.φ) (p : rationalPoints X.G) :
    p ∈ A.N.locus Y.E δ ↔ MW.LeviNorm.D A.N.chart (Y.E.project δ.val) p := by
  refine ⟨fun h => A.correspondence h, fun h => ?_⟩
  have hm := A.N.model_of_D h
  exact ⟨A.N.strong_of_related (p := ⟨p, hm⟩) h.1, hm, h.1⟩

theorem projectPair_surjective : Function.Surjective A.projectPair := by
  rintro ⟨⟨δ, p⟩, h⟩
  obtain ⟨q, rfl⟩ := Y.S.action.surjective δ
  have hm := A.N.model_of_D h
  have hs := A.N.strong_of_related (δ := Y.E.project q) (p := ⟨p, hm⟩) h.1
  exact ⟨⟨(⟨q, Y.E.regular_of_strong A.N hs⟩, p), hs, hm, h.1⟩, rfl⟩

theorem relevant_iff : MW.LeviNorm.Relevant A.N.chart ↔ Nonempty (A.N.Pairs Y.E) := by
  constructor
  · rintro ⟨δ, p, h⟩
    obtain ⟨x, _⟩ := A.projectPair_surjective ⟨(δ, p), h⟩
    exact ⟨x⟩
  · rintro ⟨x⟩
    exact ⟨_, _, (A.projectPair x).property⟩

omit [CharZero F] in
/-- The fibers of the projection are principal homogeneous spaces for the
rational points of the auxiliary central torus. -/
theorem projectPair_eq_iff (x y : A.N.Pairs Y.E) :
    A.projectPair x = A.projectPair y ↔ x.val.2 = y.val.2 ∧
      ∃! c, Y.E.includeCenter c * x.val.1.val = y.val.1.val := by
  simp only [projectPair, Subtype.ext_iff, Prod.mk.injEq]
  constructor
  · rintro ⟨he, hp⟩
    have h : y.val.1.val * x.val.1.val⁻¹ ∈ Y.E.project.ker := by
      rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
    rw [Y.S.action.kernel] at h
    obtain ⟨c, hc⟩ := h
    refine ⟨hp, c, eq_mul_inv_iff_mul_eq.mp hc, ?_⟩
    intro a ha
    have hi : Mono Y.E.i.hom.hom := Y.E.closed.mono_overHom
    apply (cancel_mono Y.E.i.hom.hom).mp
    change Y.E.includeCenter a = Y.E.includeCenter c
    rw [hc, ← ha, mul_inv_cancel_right]
  · rintro ⟨hp, c, hc, _⟩
    have h : Y.E.includeCenter c ∈ Y.E.project.ker := by
      rw [Y.S.action.kernel]
      exact ⟨c, rfl⟩
    exact ⟨by rw [← hc, map_mul, MonoidHom.mem_ker.mp h, one_mul], hp⟩

omit [CharZero F] in
/-- In a fixed fiber the unique translation carries the inverse auxiliary
character in the normalized factor. -/
theorem factor_on_fiber (x y : A.N.Pairs Y.E) (he : A.projectPair x = A.projectPair y) :
    ∃! c, Y.E.includeCenter c * x.val.1.val = y.val.1.val ∧
      A.A.Δ y = (Y.S.χ c)⁻¹ * A.A.Δ x := by
  obtain ⟨hp, c, hc, hu⟩ := (A.projectPair_eq_iff x y).mp he
  refine ⟨c, ⟨hc, ?_⟩, fun a ha => hu a ha.1⟩
  have hg : geometricConjugate Y.φ (Y.E.includeCenter c * x.val.1.val) y.val.1.val := by
    rw [hc]
    exact ⟨1, TwistedSpace.conj_one _ _⟩
  have h := A.A.law x.val.1 y.val.1 c hg 1 x.val.2
  rw [TwistedSpace.conj_one, map_one, Units.val_one, mul_one] at h
  have eval (z : A.N.Pairs Y.E) :
      A.N.extend Y.E A.A.Δ z.val.1 z.val.2 = (A.A.Δ z : ℂ) := by
    rw [NormData.extend, dite_eq_left z.property]
  rw [eval x, hp, eval y] at h
  exact Units.ext h

/-- A rational pair over the image of the target Levi lifts to an auxiliary
point regular in the Levi and in the ambient target, at this same source. -/
theorem lift_levi (W : TargetLevi Y V) {δ : rationalPoints V.H} {p : rationalPoints X.G}
    (h : MW.LeviNorm.D A.N.chart (W.W.down.chart.j δ) p) :
    ∃ q : W.W.up.regular, V.E.project q.val.val = δ ∧ p ∈ A.N.locus Y.E (W.W.up.ambient q) := by
  obtain ⟨y, rfl⟩ := V.S.action.surjective δ
  rw [← W.W.project] at h
  have m := A.N.model_of_D h
  have hs := A.N.strong_of_related (δ := Y.E.project (W.W.up.chart.j y)) (p := ⟨p, m⟩) h.1
  have ha := Y.E.regular_of_strong A.N hs
  have := Y.E.upstairs.isConnectedReductive.isAffineHom
  have := V.E.upstairs.isConnectedReductive.isAffineHom
  have hr := W.W.up.regular_of_ambient y (leviSemisimpleDescent _ _ _ _ W.W.up y ha) ha
  exact ⟨⟨⟨y, hr⟩, ha⟩, rfl, hs, m, h.1⟩

theorem excluded_iff (W : TargetLevi Y V) :
    A.Excluded W ↔ ∀ q : W.W.up.regular, W.W.up.ambient q ∈ A.N.rows Y.E →
      A.N.locus Y.E (W.W.up.ambient q) = ∅ := by
  refine ⟨fun h q _ => h.empty q, ?_⟩
  intro h δ _ p hp
  obtain ⟨q, _, hq⟩ := A.lift_levi W hp
  exact (h q hq.1).subset hq

end LocalMatching
end Langlands.Endoscopy.SimultaneousTransfer

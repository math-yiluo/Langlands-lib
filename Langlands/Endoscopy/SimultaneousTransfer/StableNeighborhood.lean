import Langlands.Endoscopy.SimultaneousTransfer.LocalCoordinates
import Langlands.Endoscopy.SimultaneousTransfer.StableSupport
import Langlands.Endoscopy.SimultaneousTransfer.StableCutoff
import Langlands.Endoscopy.SimultaneousTransfer.StableLocal
import Langlands.Endoscopy.SimultaneousTransfer.TransitionClass

noncomputable section
open CategoryTheory AlgebraicGeometry Filter Topology
open scoped CategoryTheory.MonObj
namespace Langlands.Endoscopy.SimultaneousTransfer
open Langlands.GroupScheme
open scoped PointInstances
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u z
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 800000
set_option synthInstance.maxHeartbeats 80000

variable {F : Type u} [Field F]

/-- Multiplication by an auxiliary central point preserves a regular model. -/
def Auxiliary.regularTranslate {H J : GroupScheme (Spec (CommRingCat.of F))}
    {θ : H ≅ H} {φ : J ≅ J} (E : Auxiliary θ φ) (c : rationalPoints E.C.toGrp)
    {p : rationalPoints J} (m : RegularModel φ p) : RegularModel φ (E.includeCenter c * p) := by
  have h : (J.innerIso (E.includeCenter c)).hom = 𝟙 J := by
    apply hom_ext_points
    intro U x
    have hc : J.constantPoint (E.includeCenter c) U ∈ (center J).carrier U :=
      (center J).comp_mem _ (E.central _ c)
    rw [comp_innerIso_hom, (commute_of_mem_center hc x).eq, mul_assoc, mul_inv_cancel, mul_one]
    rfl
  have he : adjointAt φ (E.includeCenter c * p) = adjointAt φ p := by
    apply Iso.ext
    rw [adjointAt, adjointAt, Iso.trans_hom, Iso.trans_hom, innerIso_mul_hom, h,
      Category.comp_id]
  exact { m with
    semisimple := by unfold TwistedSemisimple; rw [he]; exact m.semisimple
    represents := by rw [he]; exact m.represents }

namespace StableSpace
variable [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F] [CharZero F]
  (Y : StableSpace F) (y : Y.tests.Q)

/-- Downstairs points met by the stable classes with a nonzero evaluation. -/
def active : Set (rationalPoints Y.H) :=
  {z | ∃ p : Regular Y.φ, Y.tests.eval p y ≠ 0 ∧ Y.E.meets {z} p}

private theorem active_lift {z : rationalPoints Y.H} (h : z ∈ Y.active y)
    (u : rationalPoints Y.J) (hu : Y.E.project u = z) :
    ∃ v : Regular Y.φ, v.val = u ∧ Y.tests.eval v y ≠ 0 := by
  obtain ⟨p, hp, q, hq, x, hx⟩ := h
  have he : Y.E.project (Y.S.action.act x q.val) = Y.E.project u :=
    (Y.S.action.projects x q.val).trans (Eq.trans hx hu.symm)
  have hk : u * (Y.S.action.act x q.val)⁻¹ ∈ Y.E.project.ker := by
    rw [MonoidHom.mem_ker, map_mul, map_inv, he, mul_inv_cancel]
  rw [Y.S.action.kernel] at hk
  obtain ⟨c, hc⟩ := hk
  have eq : Y.E.includeCenter c * Y.S.action.act x q.val = u := by
    rw [hc, inv_mul_cancel_right]
  obtain ⟨w, rfl⟩ := Y.S.action.surjective x
  rw [Y.S.action.lifted] at eq
  have hg := (geometricConjugate_conj hq w).translate Y.E c
  rw [eq] at hg
  let m := Y.E.regularTranslate c p.property.some
  have hJ := Y.E.upstairs.isConnectedReductive
  let v : Regular Y.φ := ⟨u, StableRepresentatives.regular_of_geometric hJ m
    (StableRepresentatives.full_torus hJ Y.E.innerUp m) hg⟩
  refine ⟨v, rfl, ?_⟩
  change (Y.S.tests Y.s).eval v y ≠ 0
  rw [Stable.eval_covariance Y.s stableCovariance Y.coherent p v c hg]
  exact mul_ne_zero (Units.ne_zero _) hp

theorem active_iff (p : Regular Y.φ) :
    Y.E.project p.val ∈ Y.active y ↔ Y.tests.eval p y ≠ 0 := by
  constructor
  · intro h
    obtain ⟨v, hv, hn⟩ := Y.active_lift y h p.val rfl
    exact (show v = p from Subtype.ext hv) ▸ hn
  · intro h
    exact ⟨p, h, p, ⟨1, twistedSpace_conj_one _ _⟩, 1, twistedSpace_conj_one _ _⟩

/-- The closure adds no downstairs point with a regular lift on which the
stable orbital integral vanishes. -/
theorem closure_active_iff (p : Regular Y.φ) :
    Y.E.project p.val ∈ closure (Y.active y) ↔ Y.tests.eval p y ≠ 0 := by
  refine ⟨?_, fun h => subset_closure ((Y.active_iff y p).mpr h)⟩
  intro h he
  have loc : IsLocallyConstant (fun q : Regular Y.φ => Y.tests.eval q y) := by
    obtain ⟨f, rfl⟩ := Y.tests.kernel.mkQ_surjective y
    exact stableLocal Y.H Y.J Y.θ Y.φ Y.E Y.S Y.coherent Y.tori Y.s f
  have hg : {q : Regular Y.φ | Y.tests.eval q y = 0} ∈ 𝓝 p := by
    filter_upwards [loc.eventually_eq p] with q hq
    exact hq.trans he
  obtain ⟨U, hu, hU⟩ := (mem_nhds_subtype _ _ _).mp hg
  have hv := Y.S.action.openMap.image_mem_nhds hu
  obtain ⟨z, ⟨u, hu, he⟩, hz⟩ := (mem_closure_iff_nhds.mp h) _ hv
  obtain ⟨v, rfl, hn⟩ := Y.active_lift y hz u he
  exact hn (hU (show v ∈ Subtype.val ⁻¹' U from hu))

variable {T : Type z} [TopologicalSpace T] (C : StableParameter Y.E T)

omit [CharZero F] in
/-- A compact set of downstairs points meeting the support of the stable
evaluations, cut down to the closure of their actual projected locus. -/
theorem compact_active : ∃ K ⊆ closure (Y.active y), IsCompact K ∧
    ∀ p : Regular Y.φ, Y.tests.eval p y ≠ 0 → Y.E.meets K p := by
  obtain ⟨K, hk, hb⟩ := Stable.support Y.s y
  refine ⟨K ∩ closure (Y.active y), Set.inter_subset_right, hk.inter_right isClosed_closure, ?_⟩
  intro p hp
  obtain ⟨q, hq, x, hx⟩ := hb p hp
  exact ⟨q, hq, x, hx, subset_closure ⟨p, hp, q, hq, x, rfl⟩⟩

/-- Near a parameter with a vanishing regular lift at every point of its fiber,
all the stable evaluations vanish. -/
theorem zero_near [T2Space T] (a : T)
    (h : ∀ z, C.value z = a → ∃ p : Regular Y.φ, Y.E.project p.val = z ∧ Y.tests.eval p y = 0) :
    ∀ᶠ t in 𝓝 a, ∀ p : Regular Y.φ, C.value (Y.E.project p.val) = t → Y.tests.eval p y = 0 := by
  obtain ⟨K, hs, hk, hb⟩ := Y.compact_active y
  have ha : a ∈ (C.value '' K)ᶜ := by
    rintro ⟨z, hz, he⟩
    obtain ⟨p, rfl, hp⟩ := h z he
    exact (Y.closure_active_iff y p).mp (hs hz) hp
  filter_upwards [(hk.image C.continuous).isClosed.isOpen_compl.mem_nhds ha] with t ht
  intro p hp
  by_contra hn
  obtain ⟨q, hq, x, hx⟩ := hb p hn
  exact ht ⟨_, hx, (C.stable p q hq x).trans hp⟩

end StableSpace
end Langlands.Endoscopy.SimultaneousTransfer

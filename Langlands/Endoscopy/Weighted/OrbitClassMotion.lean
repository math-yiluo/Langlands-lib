import Langlands.Endoscopy.Weighted.MeasuredPairs

/-! # Motion of relevant orbital classes from the pullback on tests -/

noncomputable section
open Filter Topology Classical MulAction Langlands.Endoscopy.SimultaneousTransfer
open Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm OrbitalSpace
universe u v s
variable {A : Tests.{u,v}} {C : Type s} [TopologicalSpace C] {p : A.Index → C}
  {O : OrbitalSpace A p}

section Support
variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]

/-- An orbital integral on a relevant point determines its class. -/
theorem OrbitalGerm.OrbitMeasure.label_of_local {x : O.X} (L : OrbitMeasure O x)
    (hx : ∀ g : O.G, g • x = x → O.ω g = 1) (hd : L.Descends)
    {δ : Dist A} (hδ : L.Represents δ) {c : C} (hc : δ ∈ geometricAt A (classFilter p c)) :
    O.π x = c := by
  have hs := (O.fiberSupport (Set.finite_singleton c) δ).mp (by simpa using hc)
  exact Distribution.support_subset_of_mem_supportedOn (isClosed_singleton.preimage O.cont)
    hs (L.support_represents hx hd hδ).2

end Support

namespace OrbitalTranslation.Motion
variable {T : Type*} [Group T] [TopologicalSpace T] {a : T → OrbitalTranslation A}
  {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G] [TopologicalSpace X]
  {P : TwistedSpace G X} (W : Motion p a P) {z : T →* G} (hz : W.z = z)

include hz in
theorem inverse_onDist (t : T) (δ : Dist A) : (a t⁻¹).onDist ((a t).onDist δ) = δ := by
  apply LinearMap.ext
  intro f
  obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective f
  change δ (A.classOf ((a t).test ((a t⁻¹).test g))) = δ (A.classOf g)
  apply congrArg δ
  apply congrArg A.classOf
  apply W.chart.inj
  funext x
  rw [W.pull, Function.comp_apply, W.pull, Function.comp_apply, hz,
    map_inv, ← P.mul_left, inv_mul_cancel, P.one_left]

variable [T2Space C] [LocallyCompactSpace C] [TotallyDisconnectedSpace C]
  (B : O.PointMeasures)

include hz B in
/-- The inverse shift gives a left inverse on the classes of relevant points. -/
theorem inverse_label (t : T) (i : O.Relevant) :
    W.label t⁻¹ (W.label t (O.π i.val)) = O.π i.val := by
  have h := (a t).onDist_local (W.continuous.comp (continuous_const.prodMk continuous_id))
    (W.move t) _ (B.localize i)
  have h' := (a t⁻¹).onDist_local (W.continuous.comp (continuous_const.prodMk continuous_id))
    (W.move t⁻¹) _ h
  rw [W.inverse_onDist hz] at h'
  exact ((B.measure i).label_of_local i.prop (B.descends i) (B.represents i) h').symm

variable {t : T} {b : OrbitalTranslation A} (D : O.PointShift b)
  (ht : b.test = (a t).test)

omit [Group T] in
include B ht in
/-- The chart and the point action only need to induce the same pullback. -/
theorem point_label (i : O.Relevant) :
    O.π (D.point i.val) = W.label t (O.π i.val) := by
  have he : b.onTests = (a t).onTests := by
    apply LinearMap.ext
    intro f
    obtain ⟨g, rfl⟩ := A.kernel.mkQ_surjective f
    exact congrArg A.classOf (DFunLike.congr_fun ht g)
  have h := (a t).onDist_local (W.continuous.comp (continuous_const.prodMk continuous_id))
    (W.move t) _ (B.localize i)
  rw [show (a t).onDist = b.onDist from congrArg LinearMap.dualMap he.symm] at h
  apply (D.push (B.measure i)).label_of_local _ (D.descends _ (B.descends i))
    (D.represents _ (B.represents i)) h
  intro g hg
  exact i.prop g (D.point.injective ((D.commute g i.val).trans hg))

include hz D ht in
/-- Cover the translated fiber from one value on each relevant orbit of
the fixed fiber, using only the regular index motion and test pullback. -/
theorem hasValues (i : O.Relevant) {U : Set (Dist A)}
    (h : ∀ k ∈ O.fiberOrbits (O.π i.val), b.onDist (B.basicValue k) ∈ U) :
    O.HasValues (W.label t (O.π i.val)) U := by
  have hv : O.HasValues (O.π i.val) (b.onDist ⁻¹' U) := by
    apply B.hasValues_of_representatives
    intro j hj
    let k : O.RelevantOrbit := ⟨_, j, rfl⟩
    have hk : j.val ∈ orbit O.G (representative k).val := Quotient.exact (representative_spec k).symm
    refine ⟨representative k, hk, h k ?_⟩
    obtain ⟨g, hg⟩ := mem_orbit_iff.mp hk
    change O.π (representative k).val = O.π i.val
    rw [← O.invariant g, hg, hj]
  intro y hy hω
  obtain ⟨x, rfl⟩ := D.point.surjective y
  let j : O.Relevant := ⟨x, fun g hg => hω g (by rw [← D.commute, hg])⟩
  have he : W.label t (O.π j.val) = W.label t (O.π i.val) :=
    (W.point_label B D ht j).symm.trans hy
  have hx : O.π j.val = O.π i.val := by
    rw [← W.inverse_label hz B t j, he, W.inverse_label hz B t i]
  obtain ⟨L, hd, hL⟩ := hv x hx j.prop
  obtain ⟨δ, hδ, _⟩ := L.existsUnique_represents hd
  refine ⟨D.push L, D.descends L hd, fun τ hτ => ?_⟩
  rw [((D.push L).existsUnique_represents (D.descends L hd)).unique hτ (D.represents L hδ)]
  exact hL δ hδ

end OrbitalTranslation.Motion
end Langlands.Endoscopy.Weighted

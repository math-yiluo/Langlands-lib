import Langlands.Endoscopy.GeometricTransfer.JetFamily

/-! # Localization of simultaneous transfer by the Levi filtration -/

noncomputable section
set_option autoImplicit false
namespace Langlands.Endoscopy.SimultaneousTransfer.Diagram
open GeometricTransfer
universe u v w a b
variable (D : Diagram.{u,v,w}) (W : ∀ i, JetModel.{_,a,b} (D.stable i).Q)
  (U : ∀ e r, JetModel.{_,a,b} (D.auxiliary e r).Q)

/-- Localize the elliptic coordinates separately. -/
def localTuple : D.Elliptic →ₗ[ℂ] (∀ e, (W (D.top e)).Space) :=
  LinearMap.pi fun e => (W (D.top e)).loc.comp (LinearMap.proj e)

variable [∀ i, Finite (D.aut i)]

/-- Global tuples solving the equations after localization. -/
def localSolutions : Submodule ℂ D.Elliptic :=
  ⨅ k, LinearMap.ker (((D.equationModel W U k).loc).comp (D.equationMap k))

theorem mem_localSolutions (y : D.Elliptic) :
    y ∈ D.localSolutions W U ↔ ∀ k, (D.equationModel W U k).loc (D.equationMap k y) = 0 :=
  Submodule.mem_iInf _

theorem projected_le_localSolutions : D.projected ≤ D.localSolutions W U := by
  rintro _ ⟨x, rfl⟩
  exact (D.mem_localSolutions W U _).mpr fun k => by rw [D.equation_projection, map_zero]

theorem solution_atPair {y : D.Elliptic} (hy : y ∈ D.localSolutions W U)
    {i : D.Plus} (a b : D.Occurrence i) :
    (W i).loc (D.atPair a y) = (W i).loc (average (D.aut i) (D.atPair b y)) := by
  have h := (D.mem_localSolutions W U y).mp hy
  have ha : (W i).loc (D.atPair a y - average (D.aut i) (D.atPair a y)) = 0 := h (.fixedPart i a)
  have hab : (W i).loc (average (D.aut i) (D.atPair a y - D.atPair b y)) = 0 := h (.common i a b)
  rw [map_sub, sub_eq_zero] at ha
  rw [map_sub, map_sub, sub_eq_zero] at hab
  exact ha.trans hab

/-- The filtration by vanishing of all components of degree at least `n`, in local coordinates. -/
def localStep (degree : D.Plus → ℕ) (n : ℕ) : Submodule ℂ D.Elliptic :=
  ⨅ i, ⨅ (_ : n ≤ degree i), ⨅ a : D.Occurrence i,
    LinearMap.ker ((W i).loc.comp (D.atPair a))

omit [∀ i, Finite (D.aut i)] in
theorem mem_localStep (degree : D.Plus → ℕ) (n : ℕ) (y : D.Elliptic) :
    y ∈ D.localStep W degree n ↔
      ∀ i, n ≤ degree i → ∀ a : D.Occurrence i, (W i).loc (D.atPair a y) = 0 := by
  simp only [localStep, Submodule.mem_iInf, LinearMap.mem_ker, LinearMap.comp_apply]

/-- The graded input. The extension concerns only global tests. The leading term
condition asks for ordinary cuspidal representatives before imposing invariance. -/
structure JetFiltration where
  degree : D.Plus → ℕ
  cusp : ∀ i, Submodule ℂ (D.stable i).Q
  average_cusp : ∀ i x, x ∈ cusp i → average (D.aut i) x ∈ cusp i
  average_zero : ∀ i x, (W i).loc x = 0 → (W i).loc (average (D.aut i) x) = 0
  leading : ∀ n y, y ∈ D.localSolutions W U → y ∈ D.localStep W degree (n + 1) →
    ∀ i, degree i = n → ∀ a : D.Occurrence i, (W i).loc (D.atPair a y) ∈ (cusp i).map (W i).loc
  extend : ∀ n (v : D.Extended), (∀ i, degree i = n → v i ∈ cusp i ⊓ D.fixed i) →
    ∃ x : D.simultaneous, (∀ i, n < degree i → x.val i = 0) ∧ (∀ i, degree i = n → x.val i = v i)

namespace JetFiltration
variable {D W U} (F : D.JetFiltration W U)

theorem lift_at_degree (cov : D.Covered) (n : ℕ) (y : D.Elliptic)
    (hy : y ∈ D.localSolutions W U) (hn : y ∈ D.localStep W F.degree (n + 1))
    (i : D.Plus) (hi : F.degree i = n) :
    ∃ z ∈ F.cusp i ⊓ D.fixed i, ∀ a : D.Occurrence i,
      (W i).loc (D.atPair a y) = (W i).loc z := by
  obtain ⟨b⟩ := D.occurrence_nonempty cov i
  obtain ⟨z, hz, he⟩ := F.leading n y hy hn i hi b
  refine ⟨average (D.aut i) z, ⟨F.average_cusp i z hz, fun g hg => average_fixed _ g hg z⟩, ?_⟩
  intro a
  rw [D.solution_atPair W U hy a b]
  have h := F.average_zero i (D.atPair b y - z) (by rw [map_sub, he, sub_self])
  rwa [map_sub, map_sub, sub_eq_zero] at h

theorem lower (cov : D.Covered) (n : ℕ) (y : D.Elliptic)
    (hy : y ∈ D.localSolutions W U) (hn : y ∈ D.localStep W F.degree (n + 1)) :
    ∃ z ∈ D.projected, y - z ∈ D.localStep W F.degree n := by
  classical
  choose v hv ha using F.lift_at_degree cov n y hy hn
  let t : D.Extended := fun i => if hi : F.degree i = n then v i hi else 0
  obtain ⟨x, hx, he⟩ := F.extend n t (by
    intro i hi
    simpa only [t, dite_eq_left hi] using hv i hi)
  refine ⟨D.projection x, ⟨x, rfl⟩, (D.mem_localStep W F.degree n _).mpr ?_⟩
  intro i hi a
  rw [map_sub, D.atPair_projection, map_sub, sub_eq_zero]
  rcases hi.eq_or_lt with h | h
  · rw [he i h.symm, show t i = v i h.symm from dite_eq_left h.symm]
    exact ha i h.symm a
  · rw [hx i h, map_zero]
    exact (D.mem_localStep W F.degree (n + 1) _).mp hn i h a

theorem lift_step (cov : D.Covered) (n : ℕ) (y : D.Elliptic)
    (hy : y ∈ D.localSolutions W U) (hn : y ∈ D.localStep W F.degree n) :
    ∃ z ∈ D.projected, D.localTuple W z = D.localTuple W y := by
  induction n generalizing y with
  | zero =>
    refine ⟨0, D.projected.zero_mem, ?_⟩
    rw [map_zero]
    exact funext fun e => ((D.mem_localStep W F.degree 0 _).mp hn (D.top e)
      (Nat.zero_le _) (.top e)).symm
  | succ n ih =>
    obtain ⟨z, hz, he⟩ := F.lower cov n y hy hn
    obtain ⟨t, ht, h⟩ := ih (y - z) ((D.localSolutions W U).sub_mem hy
      (D.projected_le_localSolutions W U hz)) he
    exact ⟨t + z, D.projected.add_mem ht hz, by rw [map_add, h, map_sub, sub_add_cancel]⟩

include F in
theorem lift (cov : D.Covered) (y : D.Elliptic) (hy : y ∈ D.localSolutions W U) :
    ∃ z ∈ D.projected, D.localTuple W z = D.localTuple W y := by
  obtain ⟨n, hn⟩ := (Set.finite_range F.degree).bddAbove
  apply F.lift_step cov (n + 1) y hy
  exact (D.mem_localStep W F.degree _ y).mpr fun i hi =>
    ((Nat.not_succ_le_self n) (hi.trans (hn (Set.mem_range_self i)))).elim

include F in
theorem local_image (cov : D.Covered) (P : JetModel D.source.Q)
    (T : D.source.Q →ₗ[ℂ] D.Elliptic) (hT : LinearMap.range T = D.projected)
    (L : P.Space →L[ℂ] (∀ e, (W (D.top e)).Space))
    (comm : ∀ x, D.localTuple W (T x) = L (P.loc x))
    (M : ∀ k, (∀ e, (W (D.top e)).Space) →L[ℂ] (D.equationModel W U k).Space)
    (hM : ∀ k y, (D.equationModel W U k).loc (D.equationMap k y) = M k (D.localTuple W y)) :
    LinearMap.range L.toLinearMap = ⨅ k, LinearMap.ker (M k).toLinearMap := by
  let Q := JetModel.product fun e => W (D.top e)
  refine D.jet_local_image W U P Q T L comm M hM cov hT ?_
  intro y hy
  obtain ⟨z, rfl⟩ := Q.onto y
  exact F.lift cov z ((D.mem_localSolutions W U z).mpr fun k => (hM k z).trans (hy k))

end JetFiltration
end Langlands.Endoscopy.SimultaneousTransfer.Diagram

import Langlands.Endoscopy.Weighted.OrbitalPullback
import Mathlib.Topology.CompactOpen

/-! # Central translation on stable semisimple classes -/

noncomputable section
open Filter Topology MeasureTheory Langlands.Endoscopy.SimultaneousTransfer

namespace Langlands.Endoscopy.Weighted.OrbitalTranslation

universe u v

variable {X Y G H C R : Type*} [Group G] [Group H] [TopologicalSpace X] [TopologicalSpace C]
  {Q : TwistedSpace H Y} {ι : X → Y}

/-- A quotient of the semisimple locus, using the closure of the strongly
regular relation in the ambient product as in MW I.4.4 (st4). The map `ι`
passes to points over the algebraic closure. -/
structure StableProjection (Q : TwistedSpace H Y) (ι : X → Y) (C : Type*) [TopologicalSpace C] where
  ss : Set X
  regular : Set X
  sub : regular ⊆ ss
  π : ss → C
  quotient : IsQuotientMap π
  stable : ∀ x y : ss, π x = π y ↔ (x.val, y.val) ∈ closure
    {p : X × X | p.1 ∈ regular ∧ p.2 ∈ regular ∧ Q.IsConjugate ⊤ (ι p.1) (ι p.2)}

variable [TopologicalSpace G] [Group R] [TopologicalSpace R]
  {D : StableProjection Q ι C} {P : TwistedSpace G X}

/-- A central family on points and its geometric realization. Preservation
of the two loci is imposed on points before taking classes. -/
structure CentralMotion (D : StableProjection Q ι C) (P : TwistedSpace G X)
    (R : Type*) [Group R] [TopologicalSpace R] where
  top : P.IsTopological
  z : R →* G
  cont : Continuous z
  central : ∀ t, z t ∈ Subgroup.center G
  geom : R →* H
  geomCentral : ∀ t, geom t ∈ Subgroup.center H
  extend : ∀ t x, ι (P.left (z t) x) = Q.left (geom t) (ι x)
  ss : ∀ t, Set.MapsTo (P.left (z t)) D.ss D.ss
  regular : ∀ t, Set.MapsTo (P.left (z t)) D.regular D.regular

namespace CentralMotion

variable (M : CentralMotion D P R)

/-- Translation preserves and reflects geometric conjugacy. -/
theorem conjugate_iff (t : R) (x y : X) :
    Q.IsConjugate ⊤ (ι (P.left (M.z t) x)) (ι (P.left (M.z t) y)) ↔
      Q.IsConjugate ⊤ (ι x) (ι y) := by
  rw [M.extend, M.extend]
  have he (g : H) : Q.conj g (Q.left (M.geom t) (ι x)) = Q.left (M.geom t) (Q.conj g (ι x)) := by
    rw [TwistedSpace.conj, ← Q.mul_left, Subgroup.mem_center_iff.mp (M.geomCentral t),
      Q.mul_left, Q.commute]
    rfl
  constructor
  · rintro ⟨g, hg, h⟩
    refine ⟨g, hg, ?_⟩
    rw [he] at h
    have := congrArg (Q.left (M.geom t)⁻¹) h
    simpa only [← Q.mul_left, inv_mul_cancel, Q.one_left] using this
  · rintro ⟨g, hg, h⟩
    exact ⟨g, hg, by rw [he, h]⟩

theorem regular_iff (t : R) (x : X) : P.left (M.z t) x ∈ D.regular ↔ x ∈ D.regular := by
  refine ⟨fun h => ?_, fun h => M.regular t h⟩
  simpa only [map_inv, ← P.mul_left, inv_mul_cancel, P.one_left] using M.regular t⁻¹ h

def onPoints (t : R) (x : D.ss) : D.ss := ⟨P.left (M.z t) x, M.ss t x.property⟩

theorem respects (t : R) {x y : D.ss} (h : D.π x = D.π y) :
    D.π (M.onPoints t x) = D.π (M.onPoints t y) := by
  let f := P.left (M.z t)
  have hf : Continuous f := M.top.continuous_left.comp (continuous_const.prodMk continuous_id)
  let S := {p : X × X | p.1 ∈ D.regular ∧ p.2 ∈ D.regular ∧ Q.IsConjugate ⊤ (ι p.1) (ι p.2)}
  have hs : Set.MapsTo (fun p : X × X => (f p.1, f p.2)) S S := fun p hp =>
    ⟨M.regular t hp.1, M.regular t hp.2.1, (M.conjugate_iff t p.1 p.2).mpr hp.2.2⟩
  exact (D.stable _ _).mpr (hs.closure ((hf.comp continuous_fst).prodMk
    (hf.comp continuous_snd)) ((D.stable x y).mp h))

/-- The class of the translate of any chosen representative. -/
def σ (t : R) (c : C) : C := D.π (M.onPoints t (Function.surjInv D.quotient.surjective c))

theorem σ_apply (t : R) (x : D.ss) : M.σ t (D.π x) = D.π (M.onPoints t x) :=
  M.respects t (Function.surjInv_eq _ _)

theorem σ_one (c : C) : M.σ 1 c = c := by
  obtain ⟨x, rfl⟩ := D.quotient.surjective c
  rw [M.σ_apply]
  exact congrArg D.π (Subtype.ext (by simp only [onPoints, map_one, P.one_left]))

theorem σ_mul (t u : R) (c : C) : M.σ (t * u) c = M.σ t (M.σ u c) := by
  obtain ⟨x, rfl⟩ := D.quotient.surjective c
  rw [M.σ_apply, M.σ_apply, M.σ_apply]
  exact congrArg D.π (Subtype.ext (by simp only [onPoints, map_mul, P.mul_left]))

theorem continuous (t : R) : Continuous (M.σ t) := by
  apply D.quotient.continuous_iff.mpr
  have h : M.σ t ∘ D.π = D.π ∘ M.onPoints t := funext (M.σ_apply t)
  rw [h]
  exact D.quotient.continuous.comp ((M.top.continuous_left.comp
    (continuous_const.prodMk continuous_subtype_val)).subtype_mk _)

theorem tendsto (c : C) : Tendsto (fun t => M.σ t c) (𝓝 1) (𝓝 c) := by
  have h : Continuous (fun t => M.σ t c) := D.quotient.continuous.comp
    ((M.top.continuous_left.comp (M.cont.prodMk continuous_const)).subtype_mk _)
  simpa only [M.σ_one] using h.tendsto 1

/-- For a locally compact parameter group the action is jointly continuous. -/
theorem continuous_action [LocallyCompactSpace R] : Continuous (fun p : R × C => M.σ p.1 p.2) := by
  apply D.quotient.continuous_lift_prod_right
  simp only [M.σ_apply]
  exact D.quotient.continuous.comp ((M.top.continuous_left.comp
    ((M.cont.comp continuous_fst).prodMk (continuous_subtype_val.comp continuous_snd))).subtype_mk _)

variable {A : Tests.{u,v}} {q : A.Index → X} {r : A.Index → C}

/-- Compatibility with a family of index translations, for any choice of
regular indices whose class labels come from `π`. -/
theorem classes (b : R → OrbitalTranslation A)
    (h : ∀ t j, q ((b t).index j) = P.left (M.z t) (q j))
    (hss : ∀ j, q j ∈ D.ss) (hr : ∀ j, r j = D.π ⟨q j, hss j⟩) (t : R) (j : A.Index) :
    r ((b t).index j) = M.σ t (r j) := by
  rw [hr, hr, M.σ_apply]
  exact congrArg D.π (Subtype.ext (h t j))

variable [IsTopologicalGroup G] [MeasurableSpace G] [BorelSpace G]
  {dg : Measure G} (S : Stable A P dg q)

/-- An enumeration of the whole regular locus with complete sets of
rational orbits inside its geometric classes. -/
structure Presentation (D : StableProjection Q ι C) (S : Stable A P dg q) (r : A.Index → C) : Prop where
  mem : ∀ j, q j ∈ D.regular
  onto : ∀ x ∈ D.regular, ∃ j, x = q j
  label : ∀ j, r j = D.π ⟨q j, D.sub (mem j)⟩
  fiber : ∀ j x, (x ∈ D.regular ∧ Q.IsConjugate ⊤ (ι (q j)) (ι x)) ↔
    ∃ k, P.IsConjugate ⊤ x (S.rep j k)

theorem covers (E : Presentation D S r) (t : R) (i j : A.Index)
    (h : P.left (M.z t) (q i) = q j) : Covers P ⊤ (M.z t) (S.rep i) (S.rep j) := by
  apply Covers.of_loci
    (L := {x | x ∈ D.regular ∧ Q.IsConjugate ⊤ (ι (q i)) (ι x)})
    (L' := {x | x ∈ D.regular ∧ Q.IsConjugate ⊤ (ι (q j)) (ι x)})
    (E.fiber i) (E.fiber j)
  intro x
  simp only [Set.mem_ofPred_eq, ← h, M.regular_iff, M.conjugate_iff]

/-- Construct test translations with the prescribed stable class action.
Only the subgroup measure transport and scalar normalization remain to be
checked on pairs of conjugate representatives. -/
theorem translations [SecondCountableTopology G] [LocallyCompactSpace G] [dg.IsHaarMeasure]
    (E : Presentation D S r) (ht : ∀ t, S.chart.Preserved P (M.z t))
    (hm : ∀ t i j, P.left (M.z t) (q i) = q j → ∀ k l,
      P.IsConjugate ⊤ (P.left (M.z t) (S.rep i k)) (S.rep j l) →
        ∃ g, (S.orbit i k).Transport (S.orbit j l) (M.z t) g) :
    ∃ b : R → OrbitalTranslation A, (∀ t, (b t).test = S.chart.pull (ht t)) ∧
      (∀ t j, q ((b t).index j) = P.left (M.z t) (q j) ∧ (b t).factor j = 1) ∧
      ∀ t j, r ((b t).index j) = M.σ t (r j) := by
  have pos (t : R) (i : A.Index) : ∃ j, P.left (M.z t) (q i) = q j :=
    E.onto _ (M.regular t (E.mem i))
  have neg (t : R) (i : A.Index) : ∃ j, P.left (M.z t)⁻¹ (q i) = q j := by
    simpa only [map_inv] using pos t⁻¹ i
  choose b hb hq using fun t =>
    S.translation (M.central t) (ht t) (pos t) (neg t) (M.covers S E t) (hm t)
  exact ⟨b, hb, hq, M.classes b (fun t j => (hq t j).1) (fun j => D.sub (E.mem j)) E.label⟩

end CentralMotion

omit [TopologicalSpace G] [TopologicalSpace X] in
/-- The auxiliary central translations commute on the raw test space. -/
theorem Chart.commute {A : Tests.{u,v}} (c : Chart A X) {a b : G}
    (ha : c.Preserved P a) (hb : c.Preserved P b) (hz : a ∈ Subgroup.center G) :
    Function.Commute (c.pull ha) (c.pull hb) := by
  intro f
  apply c.inj
  rw [c.fn_pull, c.fn_pull, c.fn_pull, c.fn_pull]
  funext x
  simp only [Function.comp_apply, ← P.mul_left, Subgroup.mem_center_iff.mp hz b]

end Langlands.Endoscopy.Weighted.OrbitalTranslation

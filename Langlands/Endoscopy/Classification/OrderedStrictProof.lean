import Langlands.Endoscopy.Classification.OrderedStrict
import Langlands.Endoscopy.Classification.OrderedDescentProof
import Langlands.Endoscopy.Classification.LocalPrincipalTransportValue

/-! # Orbital values on a strict ordered Jacquet coset -/

noncomputable section
namespace Langlands.Endoscopy.Classification.LocalGroup
open HarmonicAnalysis MeasureTheory PrincipalCuts SimultaneousTransfer Hecke
open scoped Classical
universe g

attribute [local instance high] TwistedSpace.quotientMeasurableSpace LocalGroup.conjugation

private theorem value_of_miss {G : LocalGroup.{g}} (x : Orbit G 1) (f : SchwartzBruhat G.X)
    (h : ¬ x.Meets f) : x.value f = 0 := by
  let := x.second
  have he : weightedOrbit (TwistedSpace.ofAut (1 : MulAut G.X)) x.point le_rfl 1 f = 0 := by
    funext q
    obtain ⟨t, rfl⟩ := Quotient.exists_rep q
    have ht : (TwistedSpace.ofAut (1 : MulAut G.X)).centralizer x.point ≤
        (1 : G.X →* ℂˣ).ker := by intro y _; rfl
    rw [weightedOrbit, dite_eq_left ht]
    change 1 * f ((TwistedSpace.ofAut (1 : MulAut G.X)).conj t x.point) = 0
    rw [one_mul]
    exact by_contra fun hn => h ⟨t, hn⟩
  simp only [Orbit.value, SimultaneousTransfer.orbital, he, Pi.zero_apply, integral_zero, mul_zero]

private theorem coset_ne {G : Type g} [Group G] [TopologicalSpace G]
    [T2Space G] [NonarchimedeanGroup G] [LocallyCompactSpace G]
    [MeasurableSpace G] [BorelSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    (K : OpenSubgroup G) (hc : IsCompact (K : Set G)) (h m : G) :
    Jacquet.DeepLevel.coset μ K hc h m ≠ 0 ↔ m * h⁻¹ ∈ K := by
  change haarScale h * HeckeAlgebra.normalizedIndicator μ K hc (m * h⁻¹) ≠ 0 ↔ _
  have hs : haarScale h ≠ 0 := left_ne_zero_of_mul_eq_one (haarScale_mul_inverse h)
  have hm : (μ.real (K : Set G) : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (HeckeAlgebra.compactOpen_mass_pos μ K hc).ne'
  rw [HeckeAlgebra.normalizedIndicator_apply]
  by_cases hm' : m * h⁻¹ ∈ K
  · rw [Set.indicator_of_mem hm']
    exact iff_of_true (mul_ne_zero hs (mul_ne_zero (inv_ne_zero hm) one_ne_zero)) hm'
  · rw [Set.indicator_of_notMem hm', mul_zero, mul_zero]
    exact iff_of_false (not_not.mpr rfl) hm'

private theorem weight_eq {L : LocalGroup.{g}} {H : OpenSubgroup L.X} (C : Cut L H) (t : C.M) :
    C.weight t = (C.chart.root t : ℂ)⁻¹ := by
  let := C.na
  let := C.lc
  rw [C.half]
  exact Units.val_inv_eq_inv_val _

set_option maxHeartbeats 850000 in
/-- A single pair of normalized orbit labels computes every measured row at the strict translate. -/
theorem orderedStrict : OrderedStrictStatement.{g} := by
  intro hs L H C b f T hc n h hcoset
  let := C.na
  let := C.lc
  let := C.lcM
  let := C.haarM
  let naG : NonarchimedeanGroup (L.acted H).X := C.na
  let naM : NonarchimedeanGroup C.leviGroup.X := inferInstanceAs (NonarchimedeanGroup C.M)
  let riG : (L.acted H).haar.IsMulRightInvariant := hcoset.1
  let riM : C.leviGroup.haar.IsMulRightInvariant := hcoset.2.1
  let z := b.val ^ n
  let F := T.imageCoset (Cut.measure L H) n h
  let φ := Jacquet.DeepLevel.coset C.dm T.preimage hc h
  -- Put the Levi level and both tests in the coordinates of strict descent.
  have hk : C.descent.level T.K = T.preimage := by
    ext m
    change C.chart.i m ∈ T.K ↔ m.val ∈ T.K
    rw [C.inclusion]
  have hcompact : IsCompact (C.descent.level T.K : Set C.M) := by rw [hk]; exact hc
  have hφ (m : C.M) : φ m ≠ 0 ↔ m * h⁻¹ ∈ C.descent.level T.K := by
    rw [hk]
    exact coset_ne C.dm T.preimage hc h m
  have hS (x : Orbit (L.acted H) 1) :
      (x.Meets F ↔ ∃ m, φ m ≠ 0 ∧ ∃ t, (TwistedSpace.ofAut (1 : MulAut (L.acted H).X)).conj
        t x.point = C.chart.i (z * m)) ∧
      ∀ y : Orbit C.leviGroup 1, C.descent.Corresponds z h x y → y.Meets φ →
        C.descent.Transports z x y F φ := by
    have hx := hs C.descent T.K T.compact hcompact z h x
      (Subgroup.pow_mem _ b.property n) hcoset.2.2
    have he : Jacquet.DeepLevel.coset C.leviGroup.haar (C.descent.level T.K) hcompact h = φ := by
      change Jacquet.DeepLevel.coset C.dm (C.descent.level T.K) hcompact h =
        Jacquet.DeepLevel.coset C.dm T.preimage hc h
      simp only [hk]
    have he' : ((C.descent.chart.root (z * h) : ℂ)⁻¹) •
        @Jacquet.DeepLevel.coset (L.acted H).X _ _ naG _ _ (L.acted H).haar
          T.K T.compact (C.descent.chart.i (z * h)) = F := by
      change ((C.chart.root (z * h) : ℂ)⁻¹) •
        Jacquet.DeepLevel.coset (Cut.measure L H) T.K T.compact (C.chart.i (z * h)) = _
      rw [C.inclusion, ← weight_eq]
      rfl
    dsimp only at hx
    rw [he', he] at hx
    exact hx
  have hit (y : Orbit C.leviGroup 1) :
      y.Intersects {m : C.M | m * h⁻¹ ∈ C.descent.level T.K} ↔ y.Meets φ :=
    exists_congr fun _ => (hφ _).symm
  -- The labels depend only on the orbits and the two tests.
  refine ⟨fun x => x.value F, fun y => y.value φ, ⟨?_, ?_, ?_⟩, ?_, ?_⟩
  · intro x hmiss
    apply value_of_miss
    intro hx
    obtain ⟨m, hm, t, ht⟩ := (hS x).1.mp hx
    exact hmiss ⟨t, m, (hφ m).mp hm, ht.symm⟩
  · intro y hmiss
    exact value_of_miss y φ (mt (hit y).mpr hmiss)
  · intro x y hy hxy
    exact ((hS x).2 y hxy ((hit y).mp hy)).value_eq
  · intro R A
    exact (Measured.eval_eq A _ F fun m =>
      (SchwartzBruhat.extendZero_apply_subtype H.isOpen F m).symm).symm
  · intro R A
    exact (Measured.eval_eq A φ φ fun _ => rfl).symm

end Langlands.Endoscopy.Classification.LocalGroup

import Langlands.Stabilization.Local.EpsilonPatch
import Langlands.Stabilization.Local.OrbitalExtensionProof
import Langlands.HarmonicAnalysis.Distribution.Haar

/-! # Clopen corrections in the compact orbital quotient -/

noncomputable section
open Classical Filter Topology

namespace Langlands.Stabilization.Local.Epsilon
open Endoscopy.SimultaneousTransfer Endoscopy.Weighted.OrbitalGerm Weighted HarmonicAnalysis

universe u v w z

variable {Y : Type z} [TopologicalSpace Y]

theorem eval_mem_supportedOn (A : Tests.{u,w}) (p : A.Index → Y) {U : Set Y}
    (i : A.Index) (hi : p i ∈ U) : A.eval i ∈ supportedOn A p U := by
  apply (le_iSup (fun c : U => geometricAt A (Endoscopy.Weighted.classFilter p c.val)) ⟨p i, hi⟩)
  apply (Submodule.mem_dualAnnihilator _).mpr
  intro f hf
  obtain ⟨T, hT, h⟩ := mem_comap.mp hf
  exact h (show i ∈ p ⁻¹' T from (show p i ∈ T from mem_of_mem_nhds hT))

variable {M : LeviChart.{u,v,w}} {p : M.Index → Y}

theorem Parameters.cut (P : Parameters M p) {S : Set Y} (hS : IsClopen S) (c : M.orb.compact.Q) :
    ∃ d : M.orb.compact.Q, ∀ i : M.Index,
      M.orb.compact.eval i d = if p i ∈ S then M.orb.compact.eval i c else 0 := by
  obtain ⟨f, rfl⟩ := M.orb.compact.kernel.mkQ_surjective c
  let a := (1 : LocallyConstant M.G ℂ).indicator (hS.preimage P.continuous)
  let g := Distribution.multiplyTest a f
  refine ⟨M.orb.compact.classOf g, fun i => ?_⟩
  change M.orb.value i g = if p i ∈ S then M.orb.value i f else 0
  split_ifs with hi
  · apply P.fibre
    intro x hx
    have hxS : x ∈ P.invariant ⁻¹' S := by simpa [hx] using hi
    simp [g, a, LocallyConstant.indicator_of_mem _ _ hxS]
  · rw [← map_zero (M.orb.value i)]
    apply P.fibre
    intro x hx
    have hxS : x ∉ P.invariant ⁻¹' S := by simpa [hx] using hi
    simp [g, a, LocallyConstant.indicator_of_notMem _ _ hxS]

theorem detection (hq : QuotientStatement.{u,w}) : DetectionStatement.{u,v,w,z} := by
  intro M Y _ p V hV x x' he
  apply (hq M.orb.almost).2
  intro i
  have hf := hV (p i) (M.orb.component (M.orb.ht i) (x - x'))
    (Eventually.of_forall fun j hj => by
      rw [M.orb.eval_component, map_sub, he j hj, sub_self, mul_zero])
  change ∀ᶠ j in comap p (𝓝ˢ {p i}),
    M.orb.compact.eval j (M.orb.component (M.orb.ht i) (x - x')) = 0 at hf
  rw [nhdsSet_singleton] at hf
  obtain ⟨T, hT, h⟩ := mem_comap.mp hf
  have h0 := h (show i ∈ p ⁻¹' T from (show p i ∈ T from mem_of_mem_nhds hT))
  change M.orb.compact.eval i _ = 0 at h0
  simpa [M.orb.eval_component, HeightChart.point, sub_eq_zero] using h0

theorem Parameters.combine (P : Parameters M p) (S : Y → Set Y) (hS : ∀ y, IsClopen (S y))
    (V : Set M.Index) (F : M.Index → ℂ) (c : Y → M.orb.compact.Q)
    (hc : ∀ y i, i ∈ V → p i ∈ S y → F i = M.orb.compact.eval i (c y)) (t : Finset Y) :
    ∃ d : M.orb.compact.Q, ∀ i ∈ V, M.orb.compact.eval i d =
      if ∃ y ∈ t, p i ∈ S y then F i else 0 := by
  induction t using Finset.induction_on with
  | empty => exact ⟨0, fun i _ => by simp⟩
  | @insert y t _ ih =>
    obtain ⟨d, hd⟩ := ih
    obtain ⟨e, he⟩ := P.cut (hS y) (c y - d)
    refine ⟨d + e, fun i hi => ?_⟩
    rw [map_add, he, map_sub]
    by_cases hy : p i ∈ S y
    · rw [ite_eq_left hy, ite_eq_left ⟨y, Finset.mem_insert_self _ _, hy⟩, hc y i hi hy,
        add_sub_cancel]
    · rw [ite_eq_right hy, add_zero, hd i hi]
      simp [hy]

theorem regular_near (hs : OrdinaryShalikaLaws.{u,w,z}) (A : Tests.{u,w}) (p : A.Index → Y)
    (E : Set Y) (V : Set A.Index) (hV : regularSpan A V ≤ supportedOn A p E)
    (y : Y) (Q : Dist A → Prop) (hQ : ∀ᶠ γ in equisingularNear A p {y} E, Q γ) :
    ∃ U ∈ 𝓝 y, ∀ i ∈ V, p i ∈ U → Q (A.eval i) := by
  have hnear := (hs A Y p {y} (Set.finite_singleton _)).2.1
  obtain ⟨U, hU, h⟩ := (hnear _).mp (eventually_inf_principal.mp hQ)
  rw [nhdsSet_singleton] at hU
  refine ⟨U, hU, fun i hi hiU => ?_⟩
  exact h (eval_mem_supportedOn A p i hiU) (hV (Submodule.subset_span ⟨i, hi, rfl⟩))

theorem patch (hs : OrdinaryShalikaLaws.{u,w,z}) : PatchStatement.{u,v,w,z} := by
  intro M Y _ _ p P E V hV D x hloc haway
  let F := fun i : M.Index => D (M.orb.compact.eval i) - M.orb.almost.eval i x
  have localSol : ∀ y : Y, ∃ (S : Set Y) (c : M.orb.compact.Q), IsClopen S ∧ y ∈ S ∧
      ∀ i ∈ V, p i ∈ S → F i = M.orb.compact.eval i c := by
    intro y
    obtain ⟨φ, hφ⟩ := hloc y
    obtain ⟨U, hU, h⟩ := regular_near hs M.orb.compact p E V hV y _ hφ
    obtain ⟨T, hT, ho, hy⟩ := mem_nhds_iff.mp (inter_mem hU (P.loc.eventually_eq y))
    obtain ⟨S, hS, hyS, hST⟩ := exists_isClopen_mem_of_isOpen ho hy
    refine ⟨S, φ - M.orb.component (P.height y) x, hS, hyS, ?_⟩
    intro i hi hiS
    obtain ⟨hiU, hiH⟩ := hT (hST hiS)
    have hd : D (M.orb.compact.eval i) = M.orb.compact.eval i φ := h i hi hiU
    have ht : M.orb.ht i = P.height y := (P.factor i).trans hiH
    simp [F, hd, M.orb.eval_component, HeightChart.point, ht]
  choose S c ho hy hc using localSol
  obtain ⟨K, hK, hout⟩ := haway
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover S (fun y => (ho y).isOpen)
    (fun y _ => Set.mem_iUnion.mpr ⟨y, hy y⟩)
  obtain ⟨d, hd⟩ := P.combine S ho V F c hc t
  refine ⟨d, fun i hi => ?_⟩
  rw [map_add, M.orb.eval_ofCompact, hd i hi]
  split_ifs with h
  · exact (add_sub_cancel _ _).symm
  · rw [add_zero]
    apply hout i hi
    intro hk
    obtain ⟨y, hy, hiS⟩ := Set.mem_iUnion₂.mp (ht hk)
    exact h ⟨y, hy, hiS⟩

theorem epsilonPatch : EpsilonPatchStatement.{u,v,w,z} :=
  ⟨patch, detection⟩

end Langlands.Stabilization.Local.Epsilon

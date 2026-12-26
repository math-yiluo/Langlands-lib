import Langlands.Endoscopy.Weighted.PointMeasures

/-! # Detecting an induced distribution by selected point integrals -/

noncomputable section
open Langlands.Endoscopy.SimultaneousTransfer Langlands.HarmonicAnalysis
namespace Langlands.Endoscopy.Weighted
open OrbitalGerm
universe u v o s

variable {A B : Tests.{u,v}} {C : Type o} [TopologicalSpace C] {p : A.Index → C}
  {Y : Type s} [TopologicalSpace Y] {q : B.Index → Y} {O : OrbitalSpace B q}

namespace OrbitalGerm.OrbitalSpace.PointMeasures
variable (M : O.PointMeasures) (y : Y) (U : Set (Dist B))

/-- Values in a single fiber that pass the specified condition. -/
def selected : Set (Dist B) :=
  M.value '' {i | O.π i.val = y ∧ M.value i ∈ U}

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem selected_le : Submodule.span ℂ (M.selected y U) ≤ geometricAt B (classFilter q y) := by
  apply Submodule.span_le.mpr
  rintro _ ⟨i, ⟨rfl, _⟩, rfl⟩
  exact M.localize i

theorem mem_span_selected_iff (τ : Dist B) :
    τ ∈ Submodule.span ℂ (M.selected y U) ↔
    ∀ f, (∀ i : O.Relevant, O.π i.val = y → M.value i ∈ U → (M.measure i).value f = 0) →
      τ (O.test f) = 0 := by
  let W := Submodule.span ℂ (M.selected y U)
  have hd : FiniteDimensional ℂ (geometricAt B (classFilter q y)) :=
    (Submodule.finite_dualAnnihilator_iff (W := vanishing B (classFilter q y))).mpr
      (O.fiberDimension Distribution.finiteOrbitCharacterTests y).1
  have : FiniteDimensional ℂ W := Submodule.finiteDimensional_of_le (M.selected_le y U)
  have htest (f : SchwartzBruhat O.X) : O.test f ∈ W.dualCoannihilator ↔
      ∀ i : O.Relevant, O.π i.val = y → M.value i ∈ U → (M.measure i).value f = 0 := by
    change O.test f ∈ (W.dualCoannihilator : Set B.Q) ↔ _
    rw [Submodule.coe_dualCoannihilator_span]
    constructor
    · intro hf i hy hi
      rw [← M.represents i f]
      exact hf _ ⟨i, ⟨hy, hi⟩, rfl⟩
    · rintro hf _ ⟨i, ⟨hy, hi⟩, rfl⟩
      rw [M.represents i f]
      exact hf i hy hi
  constructor
  · intro h f hf
    exact (Submodule.mem_dualCoannihilator _).mp ((htest f).mpr hf) _ h
  · intro h
    change τ ∈ W
    rw [← Subspace.dualCoannihilator_dualAnnihilator_eq (W := W), Submodule.mem_dualAnnihilator]
    intro x hx
    obtain ⟨f, rfl⟩ := O.onto x
    exact h f ((htest f).mp hx)

end OrbitalGerm.OrbitalSpace.PointMeasures

namespace Unramified.ConstantTermRows
variable [TopologicalSpace A.Index] (N : ConstantTermRows p q)
  (M : O.PointMeasures) (x : C) (γ : Dist A) (U : Set (Dist B))

/-- Vanishing of the constant term against the given distribution, tested
only on functions whose selected point integrals all vanish. -/
def Detected : Prop :=
  ∀ f, (∀ i : O.Relevant, O.π i.val = N.classes x → M.value i ∈ U →
    (M.measure i).value f = 0) → γ (N.onTests (O.test f)) = 0

/-- On a source orbit one can check the condition before passage to either quotient. -/
theorem detected_value_iff {P : OrbitalSpace A p} (D : P.PointMeasures) (j : P.Relevant) :
    N.Detected M (P.π j.val) (D.value j) U ↔
    ∀ f, (∀ i : O.Relevant, O.π i.val = N.classes (P.π j.val) → M.value i ∈ U →
      (M.measure i).value f = 0) →
      ∀ g, P.test g = N.onTests (O.test f) → (D.measure j).value g = 0 := by
  constructor
  · intro h f hf g hg
    rw [← D.represents j g, hg]
    exact h f hf
  · intro h f hf
    obtain ⟨g, hg⟩ := P.onto (N.onTests (O.test f))
    rw [← hg, D.represents j g]
    exact h f hf g hg

variable [T2Space Y] [LocallyCompactSpace Y] [TotallyDisconnectedSpace Y]

theorem detected_iff : N.Detected M x γ U ↔
    N.induce γ ∈ Submodule.span ℂ (M.selected (N.classes x) U) :=
  (M.mem_span_selected_iff (N.classes x) U (N.induce γ)).symm

/-- If all relevant points qualify, localization suffices. -/
theorem detected_of_all (hu : ∀ g, ‖(O.ω g : ℂ)‖ = 1)
    (hg : γ ∈ geometricAt A (classFilter p x))
    (ha : ∀ i : O.Relevant, O.π i.val = N.classes x → M.value i ∈ U) :
    N.Detected M x γ U := by
  apply (N.detected_iff M x γ U).mpr
  have hv : O.HasValues (N.classes x) (M.selected (N.classes x) U) := by
    intro z hz hω
    let i : O.Relevant := ⟨z, hω⟩
    refine ⟨M.measure i, M.descends i, fun τ hτ => ⟨i, ⟨hz, ha i hz⟩, ?_⟩⟩
    exact ((M.measure i).existsUnique_represents (M.descends i)).unique (M.represents i) hτ
  exact O.geometricAt_le_span (valueCoverage B Y q O hu _ _ hv) (N.localize x hg)

theorem expansion (h : N.Detected M x γ U) :
    ∃ (n : ℕ) (j : Fin n → O.Relevant) (d : Fin n → ℂ),
      (∀ k, O.π (j k).val = N.classes x ∧ M.value (j k) ∈ U) ∧
      N.induce γ = ∑ k, d k • M.value (j k) := by
  obtain ⟨f, T, hT, _, he⟩ := Submodule.mem_span_iff_exists_finset_subset.mp
    ((N.detected_iff M x γ U).mp h)
  have hval : ∀ z : T, ∃ i, (O.π i.val = N.classes x ∧ M.value i ∈ U) ∧ M.value i = z.val :=
    fun z => hT z.property
  choose j hj hj' using hval
  let e := (Fintype.equivFin T).symm
  refine ⟨_, j ∘ e, fun k => f (e k).val, fun k => hj (e k), ?_⟩
  simp only [Function.comp_apply, hj']
  exact he.symm.trans ((T.sum_attach (fun z => f z • z)).symm.trans
    (e.sum_comp (fun z : T => f z.val • z.val)).symm)

end Unramified.ConstantTermRows
end Langlands.Endoscopy.Weighted

import Langlands.Stabilization.Descent.TransferSupport
import Langlands.Endoscopy.Weighted.OrbitalGermProof

/-! # Nonzero weighted transfer forces a corresponding class -/

noncomputable section

open Filter

namespace Langlands.Stabilization.Descent.GeometricCoefficients

open Global StableCorrespondence Endoscopy.Weighted.OrbitalGerm Endoscopy.SimultaneousTransfer

universe u

variable {F : Type} [Field F] [NumberField F] {V : Finset (Place F)}

namespace Term.Germs

variable {A B : Input F V} {D : A.X.Datum} {e : Term A B D}
  (G : e.Germs) {Q : B.Class} {d : Dist B.ordinary}

/-- Empty nearby regular rows force the weighted transfer of a functional
supported at a class without a correspondent to vanish. -/
theorem vanishes (hs : G.SupportedAt Q d) (hn : ¬ ∃ O, Q ∈ endoscopicClasses e.charts O) :
    e.weightedMap d = 0 := by
  have hr : RowsNear e.rows ⊥ (G.near Q) := by
    intro U _
    filter_upwards [G.empty Q hn] with k hk
    intro h
    rw [hk h, Finset.coe_empty]
    exact Set.empty_subset _
  have ht : e.rows.IsTransfer e.transfer :=
    (transferDescent _ _ e.rows e.hasMatches e.determines).exists.choose_spec
  apply LinearMap.ext
  intro f
  have hv := hr.transfer_vanishing ht (G.detects Q) (f := f) (by
    change ∀ᶠ i in (⊥ : Filter A.ordinary.Index), A.ordinary.eval i f = 0
    simp)
  have he := (Submodule.mem_dualAnnihilator (B.lift.val.dualMap d)).mp hs _ hv
  change (Coefficient.mwCoefficient e.globalData : ℂ) • (B.lift.val.dualMap d) (e.transfer f) = 0
  rw [he, smul_zero]

/-- A nonzero weighted transfer detects a correspondent for the support class. -/
theorem corresponds (hs : G.SupportedAt Q d) (hne : e.weightedMap d ≠ 0) :
    ∃ O, Q ∈ endoscopicClasses e.charts O := by
  by_contra hn
  exact hne (G.vanishes hs hn)

end Term.Germs

namespace System.Parameters

private theorem summand {α M N : Type*} [AddCommMonoid M] [AddCommMonoid N]
    (φ : M →+ N) {s : Set α} {d : α → M} (hn : φ (∑ᶠ y ∈ s, d y) ≠ 0) :
    ∃ y ∈ s, φ (d y) ≠ 0 := by
  by_cases h : (s ∩ Function.support d).Finite
  · rw [φ.map_finsum_mem' h] at hn
    exact exists_ne_zero_of_finsum_mem_ne_zero hn
  · rw [finsum_mem_eq_zero_of_infinite h, map_zero] at hn
    exact (hn rfl).elim

/-- The support implication and its consequences for class coefficients and norm fibres. -/
theorem transferSupport : TransferSupportStatement.{u} := by
  constructor
  · intro F _ _ V A B D e G Q d
    exact G.corresponds
  intro F _ _ V S P hd
  constructor
  · intro h
    refine ⟨hd.1, fun i j => ?_⟩
    obtain ⟨G, hs⟩ := h i j
    obtain ⟨hl, hf, hc⟩ := hd.2 i j
    exact ⟨hl, hf, hc, fun Q hn => G.vanishes (hs Q) hn⟩
  · intro i j G d hs x hx
    obtain ⟨y, hy, hn⟩ := summand ((S.family i).term j).weightedMap.toAddMonoidHom
      (s := {y | (P.norm i j).onStab y = x}) (d := d) hx
    change (P.norm i j).onStab y = x at hy
    obtain ⟨Q, hQ⟩ := hd.1 (S.child i j) ((P.data (S.child i j).val).loc y)
    obtain ⟨O, hO⟩ := G.corresponds (hs Q y hQ.symm) hn
    refine ⟨y, Q, O, hy, hn, hQ.symm, hO, ?_⟩
    change (P.data i).loc x = (P.data i).chiV O
    rw [← hy, (hd.2 i j).1, ← hQ]
    exact (hd.2 i j).2.2 O hO

end System.Parameters

end Langlands.Stabilization.Descent.GeometricCoefficients

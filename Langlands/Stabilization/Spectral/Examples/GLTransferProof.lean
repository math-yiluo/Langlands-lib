import Langlands.Stabilization.Spectral.Examples.GLTransfer
import Langlands.Stabilization.Spectral.Examples.GLProjectionProof

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 4000
open AlgebraicGeometry CategoryTheory MeasureTheory
open scoped CategoryTheory.MonObj Classical

namespace Langlands.Stabilization.Spectral.Examples

open Langlands.Global Langlands.Global.AdelicGroupPoints Langlands.Stabilization.Geometric GroupScheme
  TraceFormula.TwistedDiscrete AdelicTwist.Stability Sharp Theorem

universe v w v' w' u t z

theorem glTransfer : GLTransferStatement.{v,w,v',w',u,t,z} := by
  intro F _ _ G _ _ _ D K ram I S A M _ _ _ T B R E V ν c W d X P N hm hE hp hr hv sep
  have labels (j : E.J) (hj : j ∈ E.E V) (p : (E.source j).Pair V)
      (h : (E.source j).MapsTo ν c p) (k : I) (hk : (E.source j).rows.coeff V p.1 p.2 k ≠ 0) :
      (E.source j).rows.dest p.1 = ν ∧
      (S.rep k).HasSphericalLabel K V c ∧ S.infinitesimal k = ν := by
    obtain ⟨hν, he, ⟨_, hs, ht⟩, _⟩ := (hE.each j).bounds.labels V
      (Finset.union_subset hr ((E.level V hr j).mp hj)) p.1 p.2 k hk
    obtain ⟨ψ, hψ, _⟩ := h.1
    have hu := ((E.source j).rows.center.existsUnique_iff p.1).mpr ⟨ψ, hψ⟩
    exact ⟨hu.unique hν h.1, ht.unique h.2 ▸ hs, he.trans (hu.unique hν h.1)⟩
  have active (j : E.J) (hj : j ∈ X.selectedData) : j ∈ E.E V := (Finset.mem_filter.mp hj).1
  funext i
  rw [Finset.sum_apply]
  simp only [Pi.smul_apply, smul_eq_mul]
  by_cases hi : (S.rep i).HasSphericalLabel K V c ∧ S.infinitesimal i = ν
  · obtain ⟨T', hT⟩ := sep i hi.1 hi.2
    have hfin := (E.E V).finite_toSet.biUnion fun j hj =>
      ((hE.each j).bounds.finite_incidence (hE.each j).induction.1
        (Finset.union_subset hr ((E.level V hr j).mp hj)) ν T').image Prod.snd
    obtain ⟨f, hf, hf', hn, hz⟩ := hT _ (hfin.insert X.index)
    obtain ⟨g, hg⟩ := (adelicPairTrace E N hE V hr f).1 hf
    let L : LeviEvaluation S V := {
      types := T'
      active := {i}
      visible := by
        intro k hk
        obtain rfl := Finset.mem_singleton.mp hk
        exact ⟨f, hf', hn⟩
      Λ := Unit
      Q := fun _ => Unit
      measures := fun _ => Measure.dirac ()
      r := fun _ _ => 1
      localValue := fun k _ _ => (S.rep k).character f
      convergence := fun _ _ _ => integrable_const _ }
    have hL (a : I → ℂ) : L.eval a = (S.rep i).character f * a i := by
      simp [LeviEvaluation.eval, L, GlobalWeightedCharacter.value]
    have hw : E.WeightedComparison ν c L (E.sourceTrace g) := by
      intro j hj p h
      rw [hL, AdelicEndoscopicFamily.sourceTrace, dite_eq_left hj,
        ← (hg ⟨j,hj⟩).comparison (hE.each j)
          (Finset.union_subset hr ((E.level V hr j).mp hj)) h,
        tsum_eq_single i, mul_comm]
      · rfl
      intro k hki
      by_contra hne
      obtain ⟨hk, hc⟩ := mul_ne_zero_iff.mp hne
      obtain ⟨hν, hs, he⟩ := labels j hj p h k hk
      apply hc
      apply hz k _ hki hs he
      exact Set.mem_insert_of_mem _ (Set.mem_iUnion₂.mpr
        ⟨j, hj, (p, k), ⟨hν, hk, f, hf', hc⟩, rfl⟩)
    have eval := (adelicWeightedTransfer E N hE V hr ν c L (E.sourceTrace g) hw).1
    have hval : (S.rep X.index).character f = (S.rep i).character f * S.part d V ν c i := by
      have hidx := S.part_ne_zero.mp
        (show S.part d V ν c X.index ≠ 0 by rw [X.discrete]; simp)
      rw [X.discrete]
      by_cases e : X.index = i
      · simp [e]
      · rw [hz X.index (Set.mem_insert _ _) e hidx.1 hidx.2.1, Pi.single_eq_of_ne (Ne.symm e),
          mul_zero]
    apply mul_left_cancel₀ hn
    rw [← hval, (glProjection X P N hm hE hp hr hv).2 f hf |>.2.2 g hg, Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    unfold stableValue
    rw [(eval j (active j hj)).2.tsum_eq, hL, mul_left_comm]
  · have zero : S.part d V ν c i = 0 := by
      by_contra hne
      have h := S.part_ne_zero.mp hne
      exact hi ⟨h.1, h.2.1⟩
    rw [zero]
    symm
    apply Finset.sum_eq_zero
    intro j hj
    apply mul_eq_zero_of_right
    unfold DiscreteSource.transferredPart
    have zeroSum {α : Type} {f : α → ℂ} (h : ∀ x, f x = 0) : ∑' x, f x = 0 := by simp [h]
    apply zeroSum
    intro ν'
    apply zeroSum
    intro c'
    split
    · next h =>
      by_contra hne
      exact hi (labels j (active j hj) (ν', c') h i hne).2
    · rfl

end Langlands.Stabilization.Spectral.Examples

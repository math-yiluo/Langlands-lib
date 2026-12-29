import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerReduction
import Langlands.Stabilization.Local.Weighted.Expansions.CentralizerIndexProof

/-! # From the endoscopic tensor sum to the ordinary centralizer components -/

noncomputable section
open Classical Filter Langlands.Endoscopy.SimultaneousTransfer
open Langlands.Endoscopy.Weighted.OrbitalGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v w x y z a b

namespace CentralizerReduction

variable {A : Tests.{u,v}} {W : Type w} [Group W] [TopologicalSpace W]
  {F : Type y} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] {I K : Type} [Fintype I] [Fintype K]
  {p : Filter A.Index} {L : WeightedTransfer A W} {X : CoefficientTransfer p L F I K}
  {N : ℕ} {R : EndoscopicRow.{u,v,w,x,y} X N} {J : Submodule ℤ (I → ℤ)}
  {δ : stableFibre X.p' X.s} (C : CentralizerReduction.{u,v,w,x,y,a,b} R J δ)

private theorem slots_sum (R : EndoscopicRow.{u,v,w,x,y} X N) (J : Submodule ℤ (I → ℤ))
    (δ : stableFibre X.p' X.s) :
    rhoEndoscopicJ R J δ = ∑ s : R.Slots J,
      matrixEndoscopicFactor L.datum (R.E s.1).datum • R.transferTerm J s (R.stableTerm J s δ) := by
  rw [Fintype.sum_sigma]
  simp only [rhoEndoscopicJ, LinearMap.sum_apply, LinearMap.smul_apply, Finset.smul_sum]
  rfl

theorem cancel (s : R.Slots J) (j : C.Y) : C.d s * (C.Δ' s j / C.Δ j) = 1 := by
  rw [← mul_div_assoc, div_eq_one_iff_eq (C.nonzero j)]
  apply mul_right_cancel₀ (C.nonzero C.base)
  rw [mul_assoc, C.conjugacy, ← mul_assoc, C.normalize, mul_comm]

private def summand (s : R.Slots J) :=
  ((C.diagram s).i * (C.diagram s).e * (C.diagram s).c⁻¹) • C.σ (C.project s)

private theorem term (s : R.Slots J) (h : C.Nonstandard s) :
    matrixEndoscopicFactor L.datum (R.E s.1).datum • R.transferTerm J s (R.stableTerm J s δ) =
      ∑ j, C.coeff j • C.push j (C.summand s) := by
  rw [C.index s, C.stable, map_smul, C.descent, Finset.smul_sum, Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  unfold Nonstandard at h
  rw [h, map_smul, summand, map_smul]
  simp only [smul_smul]
  congr 1
  calc
    _ = C.coeff j * ((C.diagram s).i * (C.diagram s).e * (C.diagram s).c⁻¹) *
        (C.d s * (C.Δ' s j / C.Δ j)) := by ring
    _ = _ := by rw [C.cancel, mul_one]

theorem regroup (h : ∀ s, C.Nonstandard s) :
    rhoEndoscopicJ R J δ = ∑ j, C.coeff j • C.push j C.barred := by
  have hsum : ∑ s, C.summand s = C.barred :=
    (centralizerIndex.2 _ _ C.project C.onto C.diagram C.barredIndex C.fibre C.lower).2 C.V C.σ
  rw [slots_sum, ← hsum]
  simp only [map_sum, Finset.smul_sum]
  rw [Finset.sum_comm (s := Finset.univ (α := C.Y))]
  exact Finset.sum_congr rfl fun s _ => C.term s (h s)

theorem compare_rho (h : ∀ s, C.Nonstandard s) (O : OrbitalWeights.{u,v,w,x,y,z} R)
    (ho : C.Ordinary O) : rhoEndoscopicJ R J δ = O.rho J (X.fibre δ) := by
  rw [C.regroup h, C.transfer, map_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [map_smul, ho j]

end CentralizerReduction

theorem centralizerReduction : CentralizerReductionStatement.{u,v,w,x,y,z,a,b} := by
  intro A p W _ _ F _ _ _ _ _ N I K _ _ L X R J δ C
  refine ⟨?_, C.cancel, C.regroup, C.compare_rho⟩
  intro h
  rw [CentralizerReduction.slots_sum]
  exact Finset.sum_eq_zero (fun s _ => isEmptyElim (C.project s))

end Langlands.Stabilization.Local.Weighted.Expansions

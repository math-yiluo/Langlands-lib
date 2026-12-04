import Langlands.Analysis.HilbertSumSpectralComponents
import Langlands.Global.GeneralLinearResidualIntervalCentreSpectrum
import Langlands.Representation.Unramified.TwistedHeckeScalars
import Mathlib.MeasureTheory.Function.LpSpace.Basic

/-! # Joint Hecke eigenvectors on interval centre spaces -/

noncomputable section

open Filter MeasureTheory MeasureTheory.Measure
open Langlands.Unramified

set_option autoImplicit false

namespace Langlands.Global.GeneralLinearResidual

variable {k r : ℕ}

/-- The Satake parameters of the translated interval blocks, as an eigenvalue
multiset of the ambient rank. -/
def intervalEigenvalues (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) :
    Eigenvalues (r + 1) := by
  let phase (i : Fin k) := Complex.exp (((-Real.log q * s.val i : ℝ) : ℂ) * Complex.I)
  refine ⟨(Finset.univ : Finset (Σ i, Fin (m i * d i))).val.map (fun j =>
    a j.1 j.2 * Units.mk0 (phase j.1) (Complex.exp_ne_zero _)), ?_⟩
  simp [Finset.card_univ, Fintype.card_sigma, hsize]

@[simp]
theorem intervalEigenvalues_coe_map (m d : Fin k → ℕ) (hsize : ∑ i, m i * d i = r + 1)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ) (s : IntervalCentreSpace m d) :
    ((intervalEigenvalues m d hsize a q s : Multiset ℂˣ).map fun w : ℂˣ => (w : ℂ)) =
      intervalUnramifiedSpectrum m d a q s := by
  simp [intervalEigenvalues, intervalUnramifiedSpectrum, Multiset.map_map, Function.comp_def]

/-- On the nonzero part of a joint eigenvector field, its Hecke scalars
determine its Satake multiset almost everywhere. -/
theorem ae_intervalEigenvalues_eq_on_ne_zero
    {p : ℕ} [Fact p.Prime] (K : PadicField p) (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (a : ∀ i, Fin (m i * d i) → ℂˣ) (q : ℝ)
    (μ : Measure (IntervalCentreSpace m d)) (A : Eigenvalues (r + 1))
    {V : IntervalCentreSpace m d → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (v : ∀ s, V s)
    (hv : ∀ i : Fin (r + 2), ∀ᵐ s ∂μ,
      standardHeckeScalar K (intervalEigenvalues m d hsize a q s) i • v s =
        standardHeckeScalar K A i • v s) :
    ∀ᵐ s ∂μ, v s ≠ 0 → intervalEigenvalues m d hsize a q s = A := by
  have hall : ∀ᵐ s ∂μ, ∀ i : Fin (r + 2),
      standardHeckeScalar K (intervalEigenvalues m d hsize a q s) i • v s =
        standardHeckeScalar K A i • v s := Filter.eventually_all.mpr hv
  filter_upwards [hall] with s hs hne
  exact eq_of_standardHeckeScalar_eq K fun i => smul_left_injective ℂ hne (hs i)

/-- A joint spherical Hecke eigenvector field for a fixed scalar system on an
interval centre space with more than one interval vanishes almost everywhere. -/
theorem ae_eq_zero_of_intervalHeckeEigenvector
    {p : ℕ} [Fact p.Prime] (K : PadicField p) (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (hk : 1 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ] (A : Eigenvalues (r + 1))
    {V : IntervalCentreSpace m d → Type*} [∀ s, AddCommGroup (V s)] [∀ s, Module ℂ (V s)]
    (v : ∀ s, V s)
    (hv : ∀ i : Fin (r + 2), ∀ᵐ s ∂μ,
      standardHeckeScalar K (intervalEigenvalues m d hsize a q s) i • v s =
        standardHeckeScalar K A i • v s) : ∀ᵐ s ∂μ, v s = 0 := by
  refine ae_eq_zero_of_intervalUnramifiedSpectrum_eq_on_support m d hk hm hd a hq μ
    ((A : Multiset ℂˣ).map fun w : ℂˣ => (w : ℂ)) v ?_
  filter_upwards [ae_intervalEigenvalues_eq_on_ne_zero K m d hsize a q μ A v hv] with s hs hne
  simpa only [intervalEigenvalues_coe_map] using
    congrArg (fun t : Eigenvalues (r + 1) => (t : Multiset ℂˣ).map fun w : ℂˣ => (w : ℂ)) (hs hne)

/-- A nonzero interval spectral component of an irreducible summand with a
joint spherical Hecke eigenvector has one interval. The parameter of that
component is zero and its Satake multiset is the one of the summand. -/
theorem intervalSpectralComponent_eq_one_of_hecke
    {H E W : Type*} [Monoid H] [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    [NormedAddCommGroup W] [NormedSpace ℂ W]
    (ρ : Representation ℂ H E) {P : Submodule ℂ E}
    (hP : Langlands.Analysis.IsIrreducibleSubrepresentation ρ P)
    {p : ℕ} [Fact p.Prime] (K : PadicField p) (m d : Fin k → ℕ)
    (hsize : ∑ i, m i * d i = r + 1) (hk : 0 < k) (hm : ∀ i, 0 < m i) (hd : ∀ i, 0 < d i)
    (a : ∀ i, Fin (m i * d i) → ℂˣ) {q : ℝ} (hq : 1 < q)
    (μ : Measure (IntervalCentreSpace m d)) [IsAddHaarMeasure μ] (A : Eigenvalues (r + 1))
    (B : E →L[ℂ] Lp W 2 μ) (hInv : ∀ g x, x ∈ P → B x = 0 → B (ρ g x) = 0)
    (hB : ∃ y ∈ P, B y ≠ 0) {x : E} (hxP : x ∈ P) (hx : x ≠ 0)
    (hEig : ∀ i : Fin (r + 2), ∀ᵐ s ∂μ,
      standardHeckeScalar K (intervalEigenvalues m d hsize a q s) i • (B x) s =
        standardHeckeScalar K A i • (B x) s) :
    k = 1 ∧ intervalEigenvalues m d hsize a q 0 = A := by
  have hBx := Langlands.Analysis.map_ne_zero_of_isIrreducibleSubrepresentation ρ hP B hInv hB hxP hx
  have hk1 : k = 1 := by
    by_contra hk1
    exact hBx (Lp.eq_zero_iff_ae_eq_zero.mpr
      (ae_eq_zero_of_intervalHeckeEigenvector K m d hsize (by omega) hm hd a hq μ A
        (fun s => (B x) s) hEig))
  have hCentre : Subsingleton (IntervalCentreSpace m d) := by
    rw [← Module.finrank_eq_zero_iff_of_free ℝ (IntervalCentreSpace m d),
      finrank_intervalCentreSpace m d hk hm hd, hk1]
  refine ⟨hk1, ?_⟩
  have he := ae_intervalEigenvalues_eq_on_ne_zero K m d hsize a q μ A (fun s => (B x) s) hEig
  obtain ⟨s, hs⟩ : ∃ s, intervalEigenvalues m d hsize a q s = A := by
    by_contra! h
    exact hBx (Lp.eq_zero_iff_ae_eq_zero.mpr
      (he.mono fun s hs => by_contra fun hne => h s (hs hne)))
  exact (congrArg (intervalEigenvalues m d hsize a q) (hCentre.elim s 0)).symm.trans hs

end Langlands.Global.GeneralLinearResidual

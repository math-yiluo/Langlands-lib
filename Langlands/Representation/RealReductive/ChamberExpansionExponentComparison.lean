import Langlands.Analysis.ExponentialPolynomialLeadingVanishing
import Langlands.Representation.RealReductive.FaceRayDirection
import Langlands.Representation.RealReductive.RegroupedFaceRayCoefficients
import Mathlib.Topology.Baire.Lemmas

/-! # Comparison of real exponent bounds in chamber expansions -/

noncomputable section

open Filter Polynomial
open scoped Topology

set_option autoImplicit false

namespace Langlands.RealReductive.CoefficientExpansion

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

private theorem dense_injOn_exponentEvaluation
    {B : Set P.ComplexDual} (hB : B.Finite) :
    Dense {H : P.splitPart | Set.InjOn (fun ν : P.ComplexDual => ν H) B} := by
  let pairs : Set (P.ComplexDual × P.ComplexDual) := {p ∈ B ×ˢ B | p.1 ≠ p.2}
  let U (p : P.ComplexDual × P.ComplexDual) : Set P.splitPart := {H | p.1 H ≠ p.2 H}
  have hpairs : pairs.Finite := (hB.prod hB).subset fun _ h => h.1
  have hopen (p : P.ComplexDual × P.ComplexDual) : IsOpen (U p) :=
    isOpen_ne_fun
      (show Continuous (p.1 : P.splitPart →ₗ[ℝ] ℂ) from
        LinearMap.continuous_of_finiteDimensional _)
      (show Continuous (p.2 : P.splitPart →ₗ[ℝ] ℂ) from
        LinearMap.continuous_of_finiteDimensional _)
  have hdense (p : P.ComplexDual × P.ComplexDual) (hp : p ∈ pairs) : Dense (U p) := by
    let l : P.splitPart →ₗ[ℝ] ℂ := p.1 - p.2
    have hU : U p = (l.ker : Set P.splitPart)ᶜ := by
      ext H
      change (p.1 H ≠ p.2 H) ↔ ¬ (p.1 H - p.2 H = 0)
      rw [sub_eq_zero]
    rw [hU, ← interior_eq_empty_iff_dense_compl]
    by_contra hn
    have htop := l.ker.eq_top_of_nonempty_interior' (Set.nonempty_iff_ne_empty.mpr hn)
    apply hp.2
    apply DFunLike.ext
    intro H
    exact sub_eq_zero.mp (LinearMap.mem_ker.mp (show H ∈ l.ker from htop ▸ Submodule.mem_top))
  have hd := (hpairs.image U).dense_sInter (Set.forall_mem_image.mpr fun p _ => hopen p)
    (Set.forall_mem_image.mpr hdense)
  rw [Set.sInter_image] at hd
  refine hd.mono fun H hH ν hν μ hμ he => ?_
  by_contra hne
  have hp : (ν, μ) ∈ pairs := ⟨⟨hν, hμ⟩, hne⟩
  exact (Set.mem_iInter₂.mp hH (ν, μ) hp) he

private theorem mem_closure_openPositiveChamber {T : P.splitPart}
    (hT : T ∈ P.closedPositiveChamber) : T ∈ closure P.openPositiveChamber := by
  let g (t : ℝ) := T + t • P.regularElement
  have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
  have h0 : g 0 = T := by simp [g]
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  have he : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ∈ P.openPositiveChamber :=
    hpos.mono fun t ht α hα => by
      change 0 < α (T + t • P.regularElement)
      rw [map_add, map_smul, smul_eq_mul]
      exact add_pos_of_nonneg_of_pos (hT α hα) (mul_pos ht hα.2)
  rw [← h0]
  exact mem_closure_of_tendsto
    (hg.continuousAt.continuousWithinAt : Tendsto g (𝓝[>] 0) (𝓝 (g 0))) he

private def weightedAffineRayPolynomial {X : Type x} (E : CoefficientExpansion P X)
    (ν : P.ComplexDual) (a : X) (T H : P.splitPart) : ℂ[X] :=
  C (Complex.exp (ν T)) * E.affineRayPolynomial ν a T H

private theorem natDegree_weightedAffineRayPolynomial_le {X : Type x}
    (E : CoefficientExpansion P X) (ν : P.ComplexDual) (a : X) (T H : P.splitPart) :
    (weightedAffineRayPolynomial E ν a T H).natDegree ≤ E.degreeBound :=
  (natDegree_C_mul_le _ _).trans (E.natDegree_affineRayPolynomial_le ν a T H)

private theorem exponents_of_weightedAffineRayPolynomial_ne_zero {X : Type x}
    (E : CoefficientExpansion P X) {ν : P.ComplexDual} {a : X} {T H : P.splitPart}
    (hne : weightedAffineRayPolynomial E ν a T H ≠ 0) : ν ∈ E.exponents := by
  by_contra hν
  apply hne
  have hz : E.affineRayPolynomial ν a T H = 0 := by
    refine Polynomial.eq_zero_of_infinite_isRoot _
      ((Set.infinite_range_of_injective Complex.ofReal_injective).mono ?_)
    rintro _ ⟨t, rfl⟩
    change (E.affineRayPolynomial ν a T H).eval (t : ℂ) = 0
    rw [E.eval_affineRayPolynomial]
    by_contra hn
    exact hν ⟨a, T + t • H, hn⟩
  simp [weightedAffineRayPolynomial, hz]

/-- An affine ray in a strictly positive direction eventually lies in the open chamber. -/
theorem eventually_affineRay_mem_openPositiveChamber (T H : P.splitPart)
    (hH : H ∈ P.openPositiveChamber) :
    ∀ᶠ t : ℝ in atTop, T + t • H ∈ P.openPositiveChamber :=
  P.positiveRoots_finite.eventually_all.mpr fun α hα =>
    (eventually_gt_atTop (-α T / α H)).mono fun t ht => by
      rw [map_add, map_smul, smul_eq_mul]
      linarith [(div_lt_iff₀ (hH α hα)).mp ht]

private theorem eventually_shiftedAffineRayExpansion
    (E : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) {f : G → ℂ}
    (hE : E.IsChamberExpansion f) (a : R.maximalCompact × R.maximalCompact) (T H : P.splitPart)
    (hH : H ∈ P.openPositiveChamber) (m : ℝ) :
    let p ν := weightedAffineRayPolynomial E ν a T H
    let z (ν : P.ComplexDual) := ν H - (m : ℂ)
    ∀ᶠ t : ℝ in atTop,
      (Summable fun ν => ‖(p ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ))‖) ∧
      HasSum (fun ν => (p ν).eval (t : ℂ) * Complex.exp (z ν * (t : ℂ)))
        (Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ)) *
          f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2 : G))) := by
  filter_upwards [eventually_affineRay_mem_openPositiveChamber T H hH] with t ht
  obtain ⟨habs, hs⟩ := hE (T + t • H) ht a
  let c := Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ))
  have hterm (ν : P.ComplexDual) :
      c * E.term ν a (T + t • H) =
        (weightedAffineRayPolynomial E ν a T H).eval (t : ℂ) *
          Complex.exp ((ν H - (m : ℂ)) * (t : ℂ)) := by
    calc
      _ = E.coefficient ν a (T + t • H) *
          Complex.exp (ν (T + t • H) - (m : ℂ) * (t : ℂ)) := by
        rw [term, mul_left_comm, ← Complex.exp_add]
        congr 2
        ring
      _ = _ := by
        rw [weightedAffineRayPolynomial, eval_mul, eval_C, E.eval_affineRayPolynomial,
          mul_comm (Complex.exp (ν T)), mul_assoc, ← Complex.exp_add]
        congr 2
        rw [map_add, map_smul, Complex.real_smul]
        ring
  constructor
  · simp_rw [← hterm, norm_mul]
    exact habs.mul_left _
  · simp_rw [← hterm]
    exact hs.mul_left _

private theorem realPart_gap_below_maximum {X : Type x} (E : CoefficientExpansion P X)
    (hE : E.HasFiniteLeadingExponents) {H : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    {m : ℝ} (hm : ∀ ν ∈ E.leadingExponents, (ν H).re ≤ m) :
    ∃ δ > 0, ∀ ν ∈ E.exponents,
      (ν ∈ E.leadingExponents ∧ (ν H).re = m) ∨ (ν H).re - m ≤ -δ := by
  classical
  let A := P.positiveRoots_finite.toFinset.image fun α => α H
  let B := (hE.1.toFinset.filter fun ν => (ν H).re < m).image fun ν => m - (ν H).re
  let S := insert 1 (A ∪ B)
  have hS : S.Nonempty := ⟨1, Finset.mem_insert_self _ _⟩
  let δ := S.min' hS
  have hδ : 0 < δ := by
    apply (Finset.lt_min'_iff _ _).mpr
    intro r hr
    rcases Finset.mem_insert.mp hr with rfl | hr
    · exact zero_lt_one
    rcases Finset.mem_union.mp hr with hr | hr
    · obtain ⟨α, hα, rfl⟩ := Finset.mem_image.mp hr
      exact hH α (P.positiveRoots_finite.mem_toFinset.mp hα)
    · obtain ⟨ν, hν, rfl⟩ := Finset.mem_image.mp hr
      exact sub_pos.mpr (Finset.mem_filter.mp hν).2
  have hshift (η : Module.Dual ℝ P.splitPart) (hη : η ∈ AddSubmonoid.closure P.positiveRoots) :
      η = 0 ∨ δ ≤ η H := by
    induction hη using AddSubmonoid.closure_induction with
    | mem α hα =>
      have hmem : α H ∈ A :=
        Finset.mem_image_of_mem _ (P.positiveRoots_finite.mem_toFinset.mpr hα)
      exact Or.inr (Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_left B hmem)))
    | zero => exact Or.inl rfl
    | add α β _ _ ha hb =>
      rcases ha with rfl | ha
      · simpa using hb
      rcases hb with rfl | hb
      · simpa using (Or.inr ha : α = 0 ∨ δ ≤ α H)
      exact Or.inr (by change δ ≤ α H + β H; linarith)
  refine ⟨δ, hδ, fun ν hν => ?_⟩
  obtain ⟨μ, hμ, η, hη, rfl⟩ := hE.2 ν hν
  rcases hshift η hη with rfl | hηH
  · have hzero : ParabolicPair.ComplexDual.ofReal (P := P) 0 = 0 := rfl
    rw [hzero, sub_zero]
    rcases lt_or_eq_of_le (hm μ hμ) with hlt | he
    · have hmem : m - (μ H).re ∈ B :=
        Finset.mem_image_of_mem _ (Finset.mem_filter.mpr ⟨hE.1.mem_toFinset.mpr hμ, hlt⟩)
      have h := Finset.min'_le S _ (Finset.mem_insert_of_mem (Finset.mem_union_right A hmem))
      exact Or.inr (by linarith)
    · exact Or.inl ⟨hμ, he⟩
  · right
    change (μ H - (η H : ℂ)).re - m ≤ -δ
    rw [Complex.sub_re, Complex.ofReal_re]
    linarith [hm μ hμ]

/-- A real linear upper bound on the exponents of one expansion applies to the
leading exponents of any expansion of the same chamber function that has finitely
many leading exponents and the associated positive-root shift condition. -/
def ChamberExpansionExponentComparisonStatement : Prop :=
  ∀ (E F : CoefficientExpansion P (R.maximalCompact × R.maximalCompact))
    (f : G → ℂ), E.IsChamberExpansion f → F.IsChamberExpansion f → F.HasFiniteLeadingExponents →
    ∀ lam : Module.Dual ℝ P.splitPart,
      (∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ lam H) →
      ∀ ν ∈ F.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re ≤ lam H

set_option maxHeartbeats 600000 in
/-- Decay of the shifted function on open-chamber affine rays bounds every leading exponent
on the closed chamber. -/
theorem leadingExponents_le_of_affineRay_tendsto_zero
    (F : CoefficientExpansion P (R.maximalCompact × R.maximalCompact)) {f : G → ℂ}
    (hF : F.IsChamberExpansion f) (hfin : F.HasFiniteLeadingExponents)
    (lam : Module.Dual ℝ P.splitPart)
    (hdecay : ∀ T H : P.splitPart, H ∈ P.openPositiveChamber →
      ∀ (a : R.maximalCompact × R.maximalCompact) (m : ℝ), lam H < m →
      Tendsto (fun t : ℝ => Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ)) *
        f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2 : G))) atTop (𝓝 0)) :
    ∀ ν ∈ F.leadingExponents, ∀ H ∈ P.closedPositiveChamber, (ν H).re ≤ lam H := by
  classical
  have hlinear (ν : P.ComplexDual) :
      Continuous (fun H : P.splitPart => (ν H).re) :=
    Complex.continuous_re.comp (LinearMap.continuous_of_finiteDimensional
      (show P.splitPart →ₗ[ℝ] ℂ from ν))
  let good := {H : P.splitPart | Set.InjOn (fun ν : P.ComplexDual => ν H) F.leadingExponents}
  have hdense : Dense good := dense_injOn_exponentEvaluation hfin.1
  have hgood (H : P.splitPart) (hH : H ∈ P.openPositiveChamber) (hg : H ∈ good) :
      ∀ ν ∈ F.leadingExponents, (ν H).re ≤ lam H := by
    intro ν hν
    by_contra! hlt
    obtain ⟨μ, hμ', hmax⟩ := Finset.exists_max_image hfin.1.toFinset (fun η => (η H).re)
      ⟨ν, hfin.1.mem_toFinset.mpr hν⟩
    have hμ : μ ∈ F.leadingExponents := hfin.1.mem_toFinset.mp hμ'
    let m := (μ H).re
    have hm (η : P.ComplexDual) (hη : η ∈ F.leadingExponents) : (η H).re ≤ m :=
      hmax η (hfin.1.mem_toFinset.mpr hη)
    obtain ⟨a, T, hne⟩ := hμ.1
    let z (η : P.ComplexDual) := η H - (m : ℂ)
    let q (η : P.ComplexDual) := weightedAffineRayPolynomial F η a T H
    let g (t : ℝ) := Complex.exp ((P.rho (T + t • H) : ℂ) - (m : ℂ) * (t : ℂ)) *
      f ((a.1 : G) * (P.splitPartExp (T + t • H) : G) * (a.2 : G))
    have hsumF := eventually_shiftedAffineRayExpansion F hF a T H hH m
    have hg₀ : Tendsto g atTop (𝓝 0) := hdecay T H hH a m (hlt.trans_le (hm ν hν))
    let B : Set P.ComplexDual := {η ∈ F.leadingExponents | (η H).re = m}
    obtain ⟨δ, hδ, hδgap⟩ := realPart_gap_below_maximum F hfin hH hm
    have hq := Langlands.Analysis.exponentialPolynomialLeadingVanishing q z F.degreeBound g
      (hfin.1.subset (fun _ h => h.1) : B.Finite)
      (fun η hη θ hθ eq => hg hη.1 hθ.1 (by
        change η H - (m : ℂ) = θ H - (m : ℂ) at eq
        linear_combination eq))
      (fun η hη => by simpa [z, Complex.sub_re] using sub_eq_zero.mpr hη.2)
      hδ
      (fun η hη hn => by
        rcases hδgap η (exponents_of_weightedAffineRayPolynomial_ne_zero F hη) with he | hb
        · exact (hn he).elim
        · simpa [z, Complex.sub_re] using hb)
      (fun η => natDegree_weightedAffineRayPolynomial_le F η a T H)
      hsumF hg₀ μ (show μ ∈ B from ⟨hμ, rfl⟩)
    have hz := congrArg (Polynomial.eval (0 : ℂ)) hq
    have heval := F.eval_affineRayPolynomial μ a T H 0
    simp only [Complex.ofReal_zero, zero_smul, add_zero] at heval
    simp only [q, weightedAffineRayPolynomial, eval_mul, eval_C, heval, Polynomial.eval_zero] at hz
    exact (mul_ne_zero (Complex.exp_ne_zero _) hne) hz
  intro ν hν
  let C := {H : P.splitPart | (ν H).re ≤ lam H}
  have hclosed : IsClosed C := isClosed_le (hlinear ν) lam.continuous_of_finiteDimensional
  have hC : P.openPositiveChamber ⊆ C := by
    intro H hH
    by_contra hn
    have hopen := P.isOpen_openPositiveChamber.inter hclosed.isOpen_compl
    obtain ⟨H', hg, hH', hn'⟩ := hdense.exists_mem_open hopen ⟨H, hH, hn⟩
    exact hn' (hgood H' hH' hg ν hν)
  intro H hH
  exact (closure_minimal hC hclosed) (mem_closure_openPositiveChamber hH)

set_option maxHeartbeats 600000 in
theorem chamberExpansionExponentComparison : ChamberExpansionExponentComparisonStatement (P := P) := by
  classical
  intro E F f hE hF hfin lam hbound
  apply F.leadingExponents_le_of_affineRay_tendsto_zero hF hfin lam
  intro T H hH a m hm
  let z (η : P.ComplexDual) := η H - (m : ℂ)
  let p (η : P.ComplexDual) := weightedAffineRayPolynomial E η a T H
  let A : Set P.ComplexDual := {η | p η ≠ 0}
  let term (t : ℝ) (η : P.ComplexDual) := (p η).eval (t : ℂ) * Complex.exp (z η * (t : ℂ))
  have hsum := eventually_shiftedAffineRayExpansion E hE a T H hH m
  obtain ⟨s, hs⟩ := eventually_atTop.mp hsum
  have htail : Tendsto (fun t : ℝ => ∑' η : A, term t η) atTop (𝓝 0) :=
    Langlands.Analysis.tendsto_tsum_exponentialPolynomialTail
      (fun η : A => p η.val) (fun η => z η.val) E.degreeBound s (sub_pos.mpr hm)
      (fun η => natDegree_weightedAffineRayPolynomial_le E η.val a T H)
      (fun η => by
        change (η.val H - (m : ℂ)).re ≤ -(m - lam H)
        rw [Complex.sub_re, Complex.ofReal_re]
        linarith [hbound _ (exponents_of_weightedAffineRayPolynomial_ne_zero E η.property) H hH])
      (fun k => ((hs (s + (k.val : ℝ)) (by simp)).1).subtype A)
  apply htail.congr'
  filter_upwards [hsum] with t ht
  have hsupp : Function.support (term t) ⊆ A := by
    intro η hη
    by_contra hzero
    exact hη (by simp [term, show p η = 0 from not_ne_iff.mp hzero])
  rw [tsum_subtype_eq_of_support_subset hsupp]
  exact ht.2.tsum_eq

end Langlands.RealReductive.CoefficientExpansion

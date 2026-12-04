import Langlands.Analysis.ComplexClopenRootFactor
import Langlands.Analysis.ComplexMonicRootProjection
import Mathlib.Algebra.MvPolynomial.Funext
import Mathlib.Algebra.Polynomial.Degree.Units
import Mathlib.Topology.Connected.Clopen

/-! # Connectedness of an irreducible monic complex root locus -/

noncomputable section

open Polynomial Set

namespace Langlands.Analysis

variable {n : ℕ} (P : Polynomial (MvPolynomial (Fin n) ℂ)) (g : MvPolynomial (Fin n) ℂ)

private theorem specialize_injective_on_open {U : Set (Fin n → ℂ)} (hU : IsOpen U)
    (hne : U.Nonempty) {Q R : Polynomial (MvPolynomial (Fin n) ℂ)}
    (h : ∀ x ∈ U, specializeComplexPolynomial Q x = specializeComplexPolynomial R x) : Q = R := by
  obtain ⟨a, ha⟩ := hne
  obtain ⟨V, hV, hVU⟩ := isOpen_pi_iff'.mp hU a ha
  refine Polynomial.ext fun k => ?_
  apply MvPolynomial.funext_set V
    (fun i => infinite_of_mem_nhds (a i) ((hV i).1.mem_nhds (hV i).2))
  intro x hx
  simpa only [specializeComplexPolynomial, Polynomial.coeff_map] using
    congrArg (fun q : Polynomial ℂ => q.coeff k) (h x (hVU hx))

private theorem not_isUnit_algebraicFactor_of_nonempty (hP : P.Monic)
    (C : Set (ComplexRootLocus P g)) (hne : C.Nonempty)
    (Q : Polynomial (MvPolynomial (Fin n) ℂ))
    (hQ : ∀ x, g.eval x ≠ 0 → specializeComplexPolynomial Q x = clopenRootFactor P g C x) :
    ¬ IsUnit Q := by
  classical
  obtain ⟨⟨⟨x, t⟩, hx, ht⟩, hC⟩ := hne
  have hr : (clopenRootFactor P g C x).eval t = 0 := by
    rw [clopenRootFactor, Polynomial.eval_prod]
    apply Finset.prod_eq_zero
      (Finset.mem_filter.mpr ⟨(mem_complexRootFinset (hP.map (MvPolynomial.eval x)).ne_zero).mpr ht,
        ⟨⟨hx, ht⟩, hC⟩⟩)
    simp
  intro hu
  have he := (hu.map (Polynomial.mapRingHom (MvPolynomial.eval x))).map (Polynomial.evalRingHom t)
  change IsUnit ((specializeComplexPolynomial Q x).eval t) at he
  rw [hQ x hx, hr] at he
  exact not_isUnit_zero he

/-- An irreducible monic polynomial has connected complex simple-root locus
over every nonempty polynomial nonvanishing locus where all roots are simple. -/
theorem connectedSpace_complexRootLocus (hP : P.Monic) (hi : Irreducible P)
    (hU : ∃ x : Fin n → ℂ, g.eval x ≠ 0)
    (hs : ∀ x, g.eval x ≠ 0 → (specializeComplexPolynomial P x).Separable) :
    ConnectedSpace (ComplexRootLocus P g) := by
  rw [connectedSpace_iff_clopen]
  constructor
  · obtain ⟨x, hx⟩ := hU
    have hd : 0 < (specializeComplexPolynomial P x).natDegree := by
      rw [hP.natDegree_map]
      apply Nat.pos_of_ne_zero
      intro he
      exact hi.not_isUnit ((hP.natDegree_eq_zero.mp he).symm ▸ isUnit_one)
    obtain ⟨t, ht⟩ := (IsAlgClosed.splits (specializeComplexPolynomial P x)).exists_eval_eq_zero
      (natDegree_pos_iff_degree_pos.mp hd).ne'
    exact ⟨⟨(x, t), hx, ht⟩⟩
  · intro C hC
    by_contra! h
    obtain ⟨Q, hQ⟩ := exists_polynomial_clopenRootFactor P g hP hs hU C hC
    obtain ⟨R, hR⟩ := exists_polynomial_clopenRootFactor P g hP hs hU Cᶜ hC.compl
    have hprod : P = Q * R := by
      apply specialize_injective_on_open
        (isOpen_ne_fun (MvPolynomial.continuous_eval g) continuous_const) hU
      intro x hx
      change specializeComplexPolynomial P x = (Q * R).map (MvPolynomial.eval x)
      rw [Polynomial.map_mul]
      exact (clopenRootFactor_mul_compl P g hP C hx (hs x hx)).symm.trans <|
        congrArg₂ (· * ·) (hQ x hx).symm (hR x hx).symm
    exact (hi.isUnit_or_isUnit hprod).elim
      (not_isUnit_algebraicFactor_of_nonempty P g hP C h.1 Q hQ)
      (not_isUnit_algebraicFactor_of_nonempty P g hP Cᶜ (nonempty_compl.mpr h.2) R hR)

/-- Connectedness of the same root locus including the ramified fibers. -/
theorem connectedSpace_complexMonicHypersurface (hP : P.Monic) (hi : Irreducible P)
    (hU : ∃ x : Fin n → ℂ, g.eval x ≠ 0)
    (hs : ∀ x, g.eval x ≠ 0 → (specializeComplexPolynomial P x).Separable) :
    ConnectedSpace {w : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial P w.1).IsRoot w.2} := by
  let T := {w : (Fin n → ℂ) × ℂ // (specializeComplexPolynomial P w.1).IsRoot w.2}
  let j : ComplexRootLocus P g → T := fun w => ⟨w.val, w.property.2⟩
  let : ConnectedSpace (ComplexRootLocus P g) := connectedSpace_complexRootLocus P g hP hi hU hs
  have he : range j = (fun w : T => w.val.1) ⁻¹' {x | g.eval x ≠ 0} := by
    ext w
    constructor
    · rintro ⟨v, rfl⟩
      exact v.property.1
    · intro hw
      exact ⟨⟨w.val, hw, w.property⟩, rfl⟩
  have hd : DenseRange j := by
    rw [DenseRange, he]
    exact (dense_polynomialNonvanishing g hU).preimage
      (isOpenMap_monicPolynomialRootProjection P hP)
  rw [connectedSpace_iff_univ, ← hd.closure_range]
  exact (isConnected_range (continuous_subtype_val.subtype_mk _ : Continuous j)).closure

end Langlands.Analysis

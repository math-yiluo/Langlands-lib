import Langlands.Representation.NormalizedIntertwining.SliceLaurentCoordinates
import Langlands.Representation.RankinSelberg.DeterminantSlices
import Mathlib.Topology.Algebra.Polynomial

/-! # The topology of the active parameter line -/

noncomputable section

namespace Langlands.NormalizedIntertwining

open GeneralLinear Plancherel
open scoped Polynomial

universe uF

variable {p : ℕ} [Fact p.Prime] {F : PadicField.{uF} p} (T : F.TopologicalData)

private def coordinateToSliceCharacter (w : ℂˣ) : ParameterCharacter T Unit :=
  letI := T.topology
  let ev : (Unit → F.Carrierˣ) →ₜ* F.Carrierˣ :=
    { toFun := fun x => x ()
      map_one' := rfl
      map_mul' _ _ := rfl
      continuous_toFun := continuous_apply () }
  ⟨(T.unramifiedCharacterContinuous w).comp ev, fun _ hx =>
    T.isUnramifiedCharacter w ((mem_commonNormKernel _ _).mp hx ())⟩

@[simp]
private theorem sliceCharacterCoordinate_coordinateToSliceCharacter (w : ℂˣ) :
    sliceCharacterCoordinate T (coordinateToSliceCharacter T w) = w :=
  T.unramifiedCharacter_uniformizer w

/-- Evaluating the character at the uniformizer identifies the one-coordinate
character space with the nonzero complex numbers. -/
def sliceCharacterHomeomorph : ParameterCharacter T Unit ≃ₜ ℂˣ := by
  let := T.topology
  refine
    { toFun := sliceCharacterCoordinate T
      invFun := coordinateToSliceCharacter T
      left_inv := fun χ => sliceCharacterCoordinate_injective T
        (sliceCharacterCoordinate_coordinateToSliceCharacter T _)
      right_inv := sliceCharacterCoordinate_coordinateToSliceCharacter T
      continuous_toFun := (continuous_eval_const (fun _ : Unit => T.uniformizerUnit)).comp
        continuous_subtype_val
      continuous_invFun := ?_ }
  apply Continuous.subtype_mk
  apply (ContinuousMonoidHom.isInducing_toContinuousMap _ _).continuous_iff.mpr
  apply ContinuousMap.continuous_of_continuous_uncurry
  change Continuous (fun w : ℂˣ × (Unit → F.Carrierˣ) =>
    T.unramifiedCharacter w.1 (w.2 ()))
  simp_rw [T.unramifiedCharacter_apply]
  have hpow : Continuous (fun v : ℂˣ × ℤ => v.1 ^ v.2) :=
    continuous_prod_of_discrete_right.mpr continuous_zpow
  exact hpow.comp (continuous_fst.prodMk
    ((RankinSelberg.continuous_ord_units T).comp ((continuous_apply ()).comp continuous_snd)))

@[simp]
theorem sliceCharacterHomeomorph_apply (χ : ParameterCharacter T Unit) :
    sliceCharacterHomeomorph T χ = sliceCharacterCoordinate T χ := rfl

@[simp]
theorem sliceCharacterCoordinate_homeomorph_symm (w : ℂˣ) :
    sliceCharacterCoordinate T ((sliceCharacterHomeomorph T).symm w) = w :=
  (sliceCharacterHomeomorph T).apply_symm_apply w

/-- A nonzero ordinary polynomial has dense nonvanishing locus on the slice. -/
theorem dense_slicePolynomial_ne_zero (r : ℂ[X]) (hr : r ≠ 0) :
    Dense {χ : ParameterCharacter T Unit | r.eval (sliceCharacterCoordinate T χ : ℂ) ≠ 0} := by
  have hC : Dense {w : ℂ | r.eval w ≠ 0} := by
    rw [dense_iff_inter_open]
    rintro U hU ⟨w, hw⟩
    by_contra h
    apply infinite_of_mem_nhds w (hU.mem_nhds hw)
    refine (Polynomial.finite_setOfPred_isRoot hr).subset fun z hz => ?_
    by_contra hn
    exact h ⟨z, hz, hn⟩
  exact (hC.preimage Units.isOpenMap_val).preimage (sliceCharacterHomeomorph T).isOpenMap

/-- A regular scalar with one nonzero value is nonzero on a dense subset of the slice. -/
theorem dense_sliceRegular_ne_zero (b : RegularFunction T Unit)
    (hb : ∃ χ : ParameterCharacter T Unit, b.val χ ≠ 0) :
    Dense {χ : ParameterCharacter T Unit | b.val χ ≠ 0} := by
  obtain ⟨n, r, hr⟩ := exists_slicePolynomial T b
  obtain ⟨χ, hχ⟩ := hb
  have hne : r ≠ 0 := by
    intro h
    have hv := hr χ
    rw [h, Polynomial.eval_zero] at hv
    exact (mul_ne_zero hχ (pow_ne_zero _ (sliceCharacterCoordinate T χ).ne_zero)) hv.symm
  refine (dense_slicePolynomial_ne_zero T r hne).mono fun η hη h => ?_
  exact hη (by rw [hr, h, zero_mul])

/-- A parameter with vanishing real part has a unit-circle coordinate. -/
theorem norm_sliceCharacterCoordinate_of_re_eq_zero (s : Unit → ℂ) (hs : (s ()).re = 0) :
    ‖(sliceCharacterCoordinate T (parameterPoint T s) : ℂ)‖ = 1 := by
  rw [coe_sliceCharacterCoordinate_parameterPoint,
    RankinSelberg.spectralPoint_eq_spectralParameter _ T.residueCardinality_real_pos]
  change ‖Complex.exp (-(s ()) * (Real.log T.residueCardinality : ℂ))‖ = 1
  rw [Complex.norm_exp, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, mul_zero, sub_zero,
    Complex.neg_re, hs, neg_zero, zero_mul, Real.exp_zero]

end Langlands.NormalizedIntertwining

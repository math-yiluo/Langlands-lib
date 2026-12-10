import Langlands.Analysis.RealPolynomialNonvanishing
import Langlands.Representation.RealReductive.FaceExpansionRayLimit
import Mathlib.RingTheory.MvPolynomial.Homogeneous

/-! # Choosing a direction for coefficient extraction on a face -/

noncomputable section

open Filter
open scoped BigOperators Topology

set_option autoImplicit false

namespace Langlands.RealReductive

open Langlands.LinearLieGroup

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace

universe u v x

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {P : ParabolicPair R}

namespace ParabolicPair

theorem isOpen_openPositiveChamber (P : ParabolicPair R) : IsOpen P.openPositiveChamber := by
  have h : P.openPositiveChamber = ⋂ α ∈ P.positiveRoots, {H | 0 < α H} := by
    ext H
    simp [openPositiveChamber]
  rw [h]
  exact P.positiveRoots_finite.isOpen_biInter fun α _ =>
    (isOpen_Ioi' 0).preimage α.continuous_of_finiteDimensional

/-- A nonpositive real part that vanishes at an interior point vanishes on the
whole split component. -/
theorem realPart_eq_zero_of_mem_openPositiveChamber {ν : P.ComplexDual}
    (hnonpos : ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0)
    {H : P.splitPart} (hH : H ∈ P.openPositiveChamber) (hz : (ν H).re = 0)
    (Y : P.splitPart) : (ν Y).re = 0 := by
  have hle (Z : P.splitPart) : (ν Z).re ≤ 0 := by
    let g (t : ℝ) := H + t • Z
    have hg : Continuous g := continuous_const.add (continuous_id.smul continuous_const)
    have hg₀ : g 0 = H := by simp [g]
    have hmem : ∀ᶠ t : ℝ in 𝓝 0, g t ∈ P.openPositiveChamber :=
      hg.continuousAt.eventually (P.isOpen_openPositiveChamber.eventually_mem
        (show g 0 ∈ P.openPositiveChamber from hg₀.symm ▸ hH))
    have hev : ∀ᶠ t : ℝ in 𝓝[>] 0, g t ∈ P.openPositiveChamber :=
      hmem.filter_mono nhdsWithin_le_nhds
    obtain ⟨t, ht, htpos⟩ := (hev.and self_mem_nhdsWithin).exists
    refine nonpos_of_mul_nonpos_right ?_ (show 0 < t from htpos)
    simpa [g, map_add, map_smul, Complex.real_smul, Complex.mul_re, hz] using
      hnonpos (g t) ht
  exact le_antisymm (hle Y) (by simpa using hle (-Y))

end ParabolicPair

namespace CoefficientExpansion

variable {X : Type x} (E : CoefficientExpansion P X)

/-- The set of neutral exponents is independent of the interior ray if all
active exponents have nonpositive real part throughout the chamber. -/
theorem neutralExponents_eq_of_nonpos
    (hle : ∀ ν ∈ E.exponents, ∀ H ∈ P.openPositiveChamber, (ν H).re ≤ 0)
    {H H' : P.splitPart} (hH : H ∈ P.openPositiveChamber)
    (hH' : H' ∈ P.openPositiveChamber) : E.neutralExponents H = E.neutralExponents H' := by
  ext ν
  exact ⟨fun h => ⟨h.1, P.realPart_eq_zero_of_mem_openPositiveChamber (hle ν h.1) hH h.2 H'⟩,
    fun h => ⟨h.1, P.realPart_eq_zero_of_mem_openPositiveChamber (hle ν h.1) hH' h.2 H⟩⟩

theorem coeff_rayPolynomial (ν : P.ComplexDual) (a : X) (H : P.splitPart) (d : ℕ) :
    (E.rayPolynomial ν a H).coeff d =
      (MvPolynomial.homogeneousComponent d (E.polynomial ν a)).eval
        (fun i => ((Module.finBasis ℝ P.splitPart).repr H i : ℂ)) := by
  classical
  rw [rayPolynomial, MvPolynomial.homogeneousComponent_apply, map_sum,
    Polynomial.finsetSum_coeff, Finset.sum_filter]
  refine Finset.sum_congr rfl fun m _ => ?_
  rw [Polynomial.coeff_C_mul_X_pow]
  simp [MvPolynomial.eval_monomial, Finsupp.degree_apply, Finsupp.sum, Finsupp.prod, eq_comm]

/-- An interior ray can distinguish a finite set of exponents and preserve a
specified nonzero homogeneous part of a coefficient polynomial. -/
def GenericFaceRayDirectionStatement : Prop :=
  ∀ {X : Type x} (E : CoefficientExpansion P X) {T : Set P.ComplexDual}, T.Finite →
    ∀ (ν : P.ComplexDual) (a : X) (d : ℕ),
      MvPolynomial.homogeneousComponent d (E.polynomial ν a) ≠ 0 →
      ∃ H ∈ P.openPositiveChamber, Set.InjOn (fun μ : P.ComplexDual => μ H) T ∧
        (E.rayPolynomial ν a H).coeff d ≠ 0

set_option maxHeartbeats 600000 in
theorem exists_genericFaceRayDirection : GenericFaceRayDirectionStatement (P := P) := by
  classical
  intro X E T hT ν a d hA
  let b := Module.finBasis ℝ P.splitPart
  let coords := b.equivFunL
  let A := MvPolynomial.homogeneousComponent d (E.polynomial ν a)
  let L (μ : P.ComplexDual) : MvPolynomial (Fin (Module.finrank ℝ P.splitPart)) ℂ :=
    ∑ i, MvPolynomial.C (μ (b i)) * MvPolynomial.X i
  have hL (μ : P.ComplexDual) (H : P.splitPart) :
      (L μ).eval (fun i => (coords H i : ℂ)) = μ H := by
    change (L μ).eval (fun i => (b.repr H i : ℂ)) = μ H
    dsimp only [L]
    simp only [map_sum, map_mul, MvPolynomial.eval_C, MvPolynomial.eval_X]
    simp_rw [mul_comm (μ _), ← Complex.real_smul, ← map_smul, ← map_sum, b.sum_repr]
  let pairs := (hT.toFinset ×ˢ hT.toFinset).filter fun p => p.1 ≠ p.2
  let Q := A * ∏ p ∈ pairs, (L p.1 - L p.2)
  have hQ : Q ≠ 0 := by
    refine mul_ne_zero hA (Finset.prod_ne_zero_iff.mpr fun p hp => ?_)
    have hne := (Finset.mem_filter.mp hp).2
    intro he
    apply hne
    apply DFunLike.ext
    intro H
    simpa only [hL] using congrArg (MvPolynomial.eval fun i => (coords H i : ℂ))
      (sub_eq_zero.mp he)
  let U := coords.symm ⁻¹' P.openPositiveChamber
  have hU : IsOpen U := P.isOpen_openPositiveChamber.preimage coords.symm.continuous
  have hUn : U.Nonempty := ⟨coords P.regularElement, by
    change coords.symm (coords P.regularElement) ∈ P.openPositiveChamber
    rw [coords.symm_apply_apply]
    exact fun α hα => hα.2⟩
  have hD := Langlands.Analysis.dense_realPolynomialNonvanishing Q hQ
  obtain ⟨y, hy, hyU⟩ := hD.exists_mem_open hU hUn
  let H := coords.symm y
  have hyH : coords H = y := coords.apply_symm_apply y
  change Q.eval (fun i => (y i : ℂ)) ≠ 0 at hy
  rw [← hyH] at hy
  simp only [Q, map_mul, map_prod, map_sub, hL, mul_ne_zero_iff, Finset.prod_ne_zero_iff] at hy
  refine ⟨H, hyU, ?_, ?_⟩
  · intro μ hμ η hη he
    by_contra hne
    exact hy.2 (μ, η) (Finset.mem_filter.mpr
      ⟨Finset.mem_product.mpr ⟨hT.mem_toFinset.mpr hμ, hT.mem_toFinset.mpr hη⟩, hne⟩)
      (sub_eq_zero.mpr he)
  · rw [E.coeff_rayPolynomial]
    exact hy.1

end CoefficientExpansion

end Langlands.RealReductive

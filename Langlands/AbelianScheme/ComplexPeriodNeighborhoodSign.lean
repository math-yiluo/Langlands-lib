import Langlands.AbelianScheme.ComplexPeriodNeighborhoodTransport
import Langlands.AbelianScheme.ComplexNormalizedRegularForm

/-! # Constant sign of transported normalized forms on a period neighborhood -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.AbelianScheme.ComplexPeriodNeighborhood

open Langlands.AlgebraicGeometry.PointTopology Langlands.Shimura.RegularHodge

variable {S : Over ComplexBase} {A : AbelianScheme S.left}
  {system : ComplexExponentialSystem} {p : RationalPoint ℂ S}
  (N : ComplexPeriodNeighborhood A system p)
  {D : Type} [Ring D] [Algebra ℚ D] [Nontrivial D] (i : D →ₐ[ℚ] End0 A)

theorem periodTransport_self (q : N.neighborhood)
    (v : (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.periodTransport q q v = v := by
  simp [periodTransport]

theorem rationalPeriodTransport_self (q : N.neighborhood)
    (x : ℚ ⊗[ℤ] (system.obj (complexAbelianFiber A q.val)).periodLattice) :
    N.rationalPeriodTransport q q x = x := by
  induction x using TensorProduct.inductionOn with
  | tmul c v => rw [rationalPeriodTransport_tmul, periodTransport_self]
  | add x y hx hy => rw [map_add, hx, hy]

omit [Nontrivial D] in
/-- Transporting a regular frame to its own point gives the frame. -/
theorem transportedFrame_self (q : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q)) :
    N.transportedFrame i q q f = f := by
  apply LinearEquiv.ext
  intro a
  rw [transportedFrame_apply, rationalPeriodTransport_self]

set_option maxRecDepth 4000 in
/-- **Constant sign.** Let `f` be a regular frame at a point `q₀` of a period
neighborhood with a Riemann form `Ω₀` on the fiber at `q₀`, and suppose that
every fiber carries a Riemann form for which the normalized form of the
transported frame is a rational multiple of the normalized form of `f` and
`Ω₀`. Then the
normalized form of `f` and `Ω₀` is positive at `1` against the conjugated
complex structure of every transported frame. The function is continuous, it
never vanishes because each normalized form is positive for its own complex
structure, it is positive at `q₀`, and the neighborhood is connected. -/
theorem normalizedForm_transported_pos (q₀ : N.neighborhood)
    (f : system.RegularPeriodFrame (N.fiberAction i q₀))
    (Ω₀ : ComplexRiemannForm (system.obj (complexAbelianFiber A q₀.val)).periodLattice)
    (hrat : ∀ q : N.neighborhood,
      ∃ (Ω : ComplexRiemannForm (system.obj (complexAbelianFiber A q.val)).periodLattice) (r : ℚ),
        ∀ a a' : D, system.normalizedRegularForm (N.fiberAction i q)
          (N.transportedFrame i q₀ q f) Ω a a' =
            r * system.normalizedRegularForm (N.fiberAction i q₀) f Ω₀ a a')
    (q : N.neighborhood) :
    0 < (system.normalizedRegularForm (N.fiberAction i q₀) f Ω₀).baseChange ℝ 1
      (1 * conjugateHom (system.realRegularPeriodHom (N.fiberAction i q)
        (N.transportedFrame i q₀ q f)) Complex.I) := by
  let := rationalSchemeTopology ℂ S
  have : PathConnectedSpace N.neighborhood := N.pathConnectedSpace
  have h1 : (1 : ℝ ⊗[ℚ] D) ≠ 0 := by
    have : Module.Free ℚ D := Module.Free.of_divisionRing ℚ D
    have : Module.Flat ℚ D := Module.Flat.of_free
    have hinj : Function.Injective (Algebra.TensorProduct.includeRight : D →ₐ[ℚ] ℝ ⊗[ℚ] D) :=
      Algebra.TensorProduct.includeRight_injective (algebraMap ℚ ℝ).injective
    intro h10
    exact one_ne_zero (hinj (by rw [map_one, map_zero]; exact h10))
  let M₀ := system.normalizedRegularForm (N.fiberAction i q₀) f Ω₀
  let G := N.realFrameCoordinates i q₀ f
  let L : (Fin N.rank → ℝ) →ₗ[ℝ] ℝ :=
    -((M₀.baseChange ℝ 1).comp G.symm.toLinearMap)
  let Fq : N.neighborhood → ℝ := fun q' =>
    M₀.baseChange ℝ 1 (1 * conjugateHom (system.realRegularPeriodHom (N.fiberAction i q')
      (N.transportedFrame i q₀ q' f)) Complex.I)
  have hF : ∀ q', Fq q' = L (G (system.realRegularPeriodHom (N.fiberAction i q')
      (N.transportedFrame i q₀ q' f) Complex.I)) := by
    intro q'
    change M₀.baseChange ℝ 1 (1 * conjugateHom (system.realRegularPeriodHom (N.fiberAction i q')
        (N.transportedFrame i q₀ q' f)) Complex.I) =
      -(M₀.baseChange ℝ 1 (G.symm (G (system.realRegularPeriodHom (N.fiberAction i q')
        (N.transportedFrame i q₀ q' f) Complex.I))))
    rw [LinearEquiv.symm_apply_apply, conjugateHom_I, one_mul, map_neg]
  have hcont : Continuous Fq :=
    (L.continuous_of_finiteDimensional.comp
      (N.continuous_realRegularPeriodHom_transportedFrame i q₀ f)).congr fun q' => (hF q').symm
  have hne : ∀ q', Fq q' ≠ 0 := by
    intro q' h0
    obtain ⟨Ω, r, hr⟩ := hrat q'
    have hNM (x y : ℝ ⊗[ℚ] D) :
        (system.normalizedRegularForm (N.fiberAction i q') (N.transportedFrame i q₀ q' f)
          Ω).baseChange ℝ x y = (r : ℝ) * M₀.baseChange ℝ x y := by
      induction x using TensorProduct.inductionOn with
      | add x z hx hz => simp only [map_add, LinearMap.add_apply, hx, hz, mul_add]
      | tmul s a =>
        induction y using TensorProduct.inductionOn with
        | add y z hy hz => simp only [map_add, hy, hz, mul_add]
        | tmul t a' =>
          rw [LinearMap.BilinForm.baseChange_tmul, LinearMap.BilinForm.baseChange_tmul, hr,
            Rat.smul_def, Rat.smul_def, Rat.cast_mul, mul_assoc]
    have hpos := system.normalizedRegularForm_positive (N.fiberAction i q')
      (N.transportedFrame i q₀ q' f) Ω 1 h1
    rw [hNM] at hpos
    change 0 < (r : ℝ) * Fq q' at hpos
    rw [h0, mul_zero] at hpos
    exact lt_irrefl _ hpos
  have h0 : 0 < Fq q₀ := by
    have hpos := system.normalizedRegularForm_positive (N.fiberAction i q₀) f Ω₀ 1 h1
    change 0 < M₀.baseChange ℝ 1 (1 * conjugateHom (system.realRegularPeriodHom
      (N.fiberAction i q₀) (N.transportedFrame i q₀ q₀ f)) Complex.I)
    rw [transportedFrame_self]
    exact hpos
  by_contra hq
  push Not at hq
  have hivt := isPreconnected_univ.intermediate_value (Set.mem_univ q) (Set.mem_univ q₀)
    hcont.continuousOn
  obtain ⟨q', -, hq'⟩ := hivt ⟨hq, h0.le⟩
  exact hne q' hq'

end Langlands.AbelianScheme.ComplexPeriodNeighborhood

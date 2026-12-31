import Langlands.Stabilization.Local.WeightedPadic.IntertwiningReduction
import Langlands.Stabilization.Local.HeightCutoffProof
import Mathlib.LinearAlgebra.Countable
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Extending a polynomial identity along the domain of a weak integral -/

noncomputable section
open Classical CategoryTheory AlgebraicGeometry MeasureTheory Filter Topology

namespace Langlands.Stabilization.Local.WeightedPadic
open GroupScheme Endoscopy Endoscopy.SimultaneousTransfer Spectral TwistPolynomial QuotientIntegration
open scoped Endoscopy.SimultaneousTransfer.PointInstances
attribute [local instance] Weighted.twistedPointTotallyDisconnected
attribute [local instance high] TwistedSpace.quotientMeasurableSpace
attribute [local instance] TwistedSpace.quotientBorelSpace

universe u v r t

namespace StandardChart

variable {E : Type v} [AddCommGroup E] [Module ℝ E] {Λ : AddSubgroup E}

/-! ## Coefficient uniqueness for summable series -/

private theorem countable (hΛ : FullLattice Λ) : Countable Λ := by
  obtain ⟨n,b,rfl⟩ := hΛ
  exact inferInstanceAs (Countable (Submodule.span ℤ (Set.range b)))

theorem series_zero (hΛ : FullLattice Λ) (z : ComplexTwist Λ) (c : Λ → ℂ)
    (h : ∀ s, HasSum (fun x => twistValues (z * unitary s) x * c x) 0) : ∀ x, c x = 0 := by
  intro y
  let := countable hΛ
  obtain ⟨σ,⟨hσ,hp⟩,_⟩ := (spectralMeasure Λ hΛ).2.2.1
  let d := fun x => twistValues z x * c x
  have hd : Summable (fun x => ‖d x‖) := by
    have h0 := (h 0).summable.norm
    have he : z * unitary 0 = z := by rw [unitary_zero]; exact mul_one z
    rw [he] at h0
    exact h0
  let f := fun x s => d x * phase (x-y) s
  have hf (s) : HasSum (fun x => f x s) 0 := by
    have hs := (h s).mul_left (phase (-y) s)
    rw [mul_zero] at hs
    refine hs.congr_fun fun x => ?_
    dsimp only [f,d]
    rw [val_mul, val_unitary, ← phase_sub_height]
    ac_rfl
  have hi : HasSum (fun x => ∫ s, f x s ∂σ) (∫ _, (0 : ℂ) ∂σ) := by
    refine hasSum_integral_of_dominated_convergence (fun x _ => ‖d x‖)
      (fun x => (continuous_const.mul (phase_continuous (x-y))).aestronglyMeasurable)
      (fun x => Eventually.of_forall fun s => ?_) (Eventually.of_forall fun _ => hd)
      (integrable_const _) (Eventually.of_forall hf)
    have hp' : ‖phase (x-y) s‖ = 1 := Complex.norm_exp_ofReal_mul_I _
    simp [f,hp']
  have he := hi.unique (hasSum_single y (by
    intro x hx
    simp [f,integral_const_mul,integral_phase hΛ σ,sub_eq_zero,hx]))
  simpa [f,d,integral_const_mul,integral_phase hΛ σ,val_ne] using he.symm

section
omit [Module ℝ E]

private theorem polynomial_sum (p : Λ →₀ ℂ) (z : ComplexTwist Λ) :
    HasSum (fun x => twistValues z x * p x) (laurent p (twistValues z)) := by
  unfold laurent Finsupp.sum
  simp only [smul_eq_mul]
  apply hasSum_sum_of_ne_finset_zero
  intro x hx
  simp [Finsupp.notMem_support_iff.mp hx]

private theorem convolution {c : Λ → ℂ} {z : ComplexTwist Λ} {a : ℂ}
    (d : Λ →₀ ℂ) (h : HasSum (fun x => twistValues z x * c x) a) :
    HasSum (fun x => twistValues z x * ∑ y ∈ d.support, d y * c (x-y))
      (laurent d (twistValues z) * a) := by
  simp only [laurent, Finsupp.sum, smul_eq_mul, Finset.sum_mul, Finset.mul_sum]
  apply hasSum_sum
  intro y _
  have hh := ((Equiv.subRight y).hasSum_iff.mpr h).mul_left (twistValues z y * d y)
  apply hh.congr_fun
  intro x
  change _ = twistValues z y * d y * (twistValues z (x-y) * c (x-y))
  have he := val_add z y (x-y)
  rw [add_sub_cancel] at he
  rw [he]
  ac_rfl

variable {D : Type*} [MeasurableSpace D] {μ : Measure D}

private theorem fiber_sum [Countable Λ] (q : D → Λ) (hq : ∀ x, MeasurableSet {a | q a = x})
    (f : D → ℂ) (z : ComplexTwist Λ) (h : Integrable (fun a => twistValues z (q a) * f a) μ) :
    HasSum (fun x => twistValues z x * ∫ a in {a | q a = x}, f a ∂μ)
      (∫ a, twistValues z (q a) * f a ∂μ) := by
  have hd : Pairwise (fun x y => Disjoint {a | q a = x} {a | q a = y}) := by
    intro x y hxy
    exact Set.disjoint_left.mpr (fun _ hx hy => hxy (hx.symm.trans hy))
  have hs := hasSum_integral_iUnion hq hd (h.integrableOn (s := ⋃ x, {a | q a = x}))
  rw [show (⋃ x, {a | q a = x}) = Set.univ by ext; simp, setIntegral_univ] at hs
  refine hs.congr_fun fun x => ?_
  rw [← integral_const_mul]
  apply setIntegral_congr_fun (hq x)
  intro a ha
  change q a = x at ha
  simp only [ha]

end

/-- On the entire domain of absolute convergence the scalar identity follows
from its restriction to all imaginary translates of a single twist. -/
theorem scalar_transfer {D : Type*} [MeasurableSpace D] {μ : Measure D}
    (hΛ : FullLattice Λ) (q : D → Λ) (hq : ∀ x, MeasurableSet {a | q a = x}) (f : D → ℂ)
    (p d : Λ →₀ ℂ) (z₀ : ComplexTwist Λ)
    (h : ∀ s, let z := z₀ * unitary s
              Integrable (fun a => twistValues z (q a) * f a) μ ∧
              laurent p (twistValues z) = laurent d (twistValues z) *
                ∫ a, twistValues z (q a) * f a ∂μ)
    (z : ComplexTwist Λ) (hz : Integrable (fun a => twistValues z (q a) * f a) μ) :
    laurent p (twistValues z) = laurent d (twistValues z) *
      ∫ a, twistValues z (q a) * f a ∂μ := by
  let := countable hΛ
  let c := fun x => ∫ a in {a | q a = x}, f a ∂μ
  let b := fun x => ∑ y ∈ d.support, d y * c (x-y)
  have he : ∀ x, p x - b x = 0 := by
    apply series_zero hΛ z₀
    intro s
    have hh := (polynomial_sum p (z₀ * unitary s)).sub
      (convolution d (fiber_sum q hq f _ (h s).1))
    rw [(h s).2, sub_self] at hh
    exact hh.congr_fun fun x => mul_sub _ _ _
  apply (polynomial_sum p z).unique
  refine (convolution d (fiber_sum q hq f _ hz)).congr_fun fun x => ?_
  rw [sub_eq_zero.mp (he x)]

/-! ## Recovery of the operator -/

open scoped CategoryTheory.MonObj

variable {F : Type} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] {X M : SourceSpace F}
  {L Q : SourceLevi X M} {e : Weighted.HeightImage M.α ≃+ Λ}
  {τ : TemperedOmega.{u} M}
  {H : Type r} [NormedAddCommGroup H] [NormedSpace ℂ H]
  {H' : Type t} [NormedAddCommGroup H'] [NormedSpace ℂ H']
  {m : RadicalMeasure L Q} {i : H →ₗ[ℂ] sections L e τ 0} {j : H' →ₗ[ℂ] sections Q e τ 0}
  {A : IntertwinerFraction Λ H H'}

omit [Module ℝ E] in
theorem qHeight_lc (L Q : SourceLevi X M) (e : Weighted.HeightImage M.α ≃+ Λ)
    (k : rationalPoints X.G) : IsLocallyConstant (qHeight L e Q k) := by
  intro S
  apply (leftQuotient_isOpenQuotientMap (L.L.chart.U.subgroupOf Q.L.chart.U)).isQuotientMap
    |>.isCoinducing.isOpen_preimage.mp
  exact (parHeight_lc L e S).preimage (show Continuous (fun u : Q.L.chart.U => u.val * k) from
    continuous_subtype_val.mul continuous_const)

private def test (j : H' →ₗ[ℂ] sections Q e τ 0) (v : H) (k : Q.L.chart.K)
    (ℓ : SmoothDual τ.π.representation) : (H →L[ℂ] H') →ₗ[ℂ] ℂ where
  toFun T := ℓ.val ((j (T v)).val k.val)
  map_add' T U := by simp
  map_smul' a T := by simp

private theorem test_identity {z : ComplexTwist Λ} {T : H →L[ℂ] H'}
    (h : StandardIntegral L Q e τ m i j z T) (v : H) (k : Q.L.chart.K)
    (ℓ : SmoothDual τ.π.representation) :
    Integrable (fun a => twistValues z (qHeight L e Q k.val a) *
      ℓ.val (qSection L e τ Q (i v) k.val a)) m.ν ∧
    (∫ a, twistValues z (qHeight L e Q k.val a) * ℓ.val (qSection L e τ Q (i v) k.val a) ∂m.ν) =
      test j v k ℓ T := by
  simpa only [map_smul,smul_eq_mul] using! integral_iff.mp h v k ℓ

theorem clears_of_translates (hΛ : FullLattice Λ) (hj : Function.Injective j) (z₀ : ComplexTwist Λ)
    (h : ∀ s, let z := z₀ * unitary s
              ∃ T, StandardIntegral L Q e τ m i j z T ∧
                laurent A.num (twistValues z) = laurent A.den (twistValues z) • T) :
    Clears m i j A := by
  intro z T ht
  apply ContinuousLinearMap.ext
  intro v
  apply hj
  apply extK
  intro x hx
  let k : Q.L.chart.K := ⟨x,hx⟩
  apply smoothBidual_injective_of_compact_cofinal (cofinal M) τ.π.representation τ.π.isSmooth
  apply Subtype.ext
  apply LinearMap.ext
  intro ℓ
  let R := test j v k ℓ
  change R (laurent A.num (twistValues z)) = R (laurent A.den (twistValues z) • T)
  obtain ⟨p,hp⟩ := (FiniteExpansion.of_laurent A.num).map R
  dsimp only [R] at hp ⊢
  rw [hp, map_smul, smul_eq_mul, ← (test_identity ht v k ℓ).2]
  refine scalar_transfer hΛ (qHeight L e Q k.val)
    (fun y => ((qHeight_lc L Q e k.val).isOpen_fiber y).measurableSet)
    _ p A.den z₀ ?_ z (test_identity ht v k ℓ).1
  intro s
  obtain ⟨U, hu, he⟩ := h s
  have hv := test_identity hu v k ℓ
  refine ⟨hv.1, ?_⟩
  rw [hv.2, ← hp, he, map_smul, smul_eq_mul]

end StandardChart
end Langlands.Stabilization.Local.WeightedPadic

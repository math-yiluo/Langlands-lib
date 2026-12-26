import Langlands.Stabilization.Local.Weighted.Expansions.ClassInduction
import Langlands.Stabilization.Local.Weighted.Expansions.LeviRootRestrictionProof
import Langlands.Stabilization.Local.Weighted.Expansions.LiftWeightProof
import Langlands.Stabilization.Local.Weighted.Expansions.PowerChartProof

/-! # Induction of the signed class sums

This file proves `ClassInductionStatement`, the scalar part of the lemma of
Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 1,
II.3.10, printed pp. 297–299: the scalar multiplying one induced orbital
generator in `ρ_J^G(γ^M, a)` is the sum, over the Levi spaces `L` with nonzero
`d_R^G(M, L)` and the lower classes `J'` over `J`, of `d_R^G(M, L)` times the
scalar in `ρ_{J'}^L(γ, a)`. The second part treats roots with a common positive
denominator, near one. -/

noncomputable section
open Classical Filter Topology Langlands.LocalField Langlands.Endoscopy.Weighted.LogGerm

namespace Langlands.Stabilization.Local.Weighted.Expansions

universe u v
variable {E : Type u} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {I K : Type} [Fintype K] {D : LeviRootRestriction E I K}
  {χ : (I → ℤ) → Module.Dual ℝ E} {ψ : (K → ℤ) → Module.Dual ℝ E}
  {c ρ : (I → ℤ) → E} {τ : (K → ℤ) → E}

/-- For an upper root basis `A`, the descent coefficients of all its lifts are
nonzero and the signed volume of `A` is the sum over the lifts `B` of
`d_R^G(M, L_B)` times the signed volume of `B` (MW II.3.10, p. 298). -/
lemma OrbitProjection.weight (h : OrbitProjection D χ ψ c ρ τ)
    {A : Finset (I → ℤ)} (hA : A ∈ rootBases D.T D.n) :
    (∀ B ∈ rootLifts D.S (integralPull D.M) A,
      descentD D.aG D.aR D.aM (liftLevi D.aR D.b B) ≠ 0) ∧
    basisWeight χ ρ A = ∑ B ∈ rootLifts D.S (integralPull D.M) A,
      descentD D.aG D.aR D.aM (liftLevi D.aR D.b B) * basisWeight ψ τ B := by
  have hs : A ⊆ D.T := Finset.mem_powerset.mp (Finset.mem_filter.mp hA).1
  refine (liftWeight I K D.S (integralPull D.M) A).2 E D.aG D.aR D.aM χ ψ c ρ D.b τ
    D.hGM D.hMR (fun α ha => h.upper α (hs ha)) (h.basis A hA) ?_ (fun α ha => h.proj α (hs ha))
  intro β hb ha
  exact ⟨(h.lower β hb (hs ha)).1, (D.realizes β hb).1, (h.lower β hb (hs ha)).2⟩

/-- The weighted sum over the upper bases of a lattice `J`, with factors `x` on
upper roots and `y` on lower roots that agree under restriction, regrouped by Levi
space and lower lattice (MW II.3.10, pp. 298–299). -/
lemma OrbitProjection.weighted (h : OrbitProjection D χ ψ c ρ τ)
    (J : Submodule ℤ (I → ℤ)) (x : (I → ℤ) → ℂ) (y : (K → ℤ) → ℂ)
    (hy : ∀ β ∈ D.S, x (integralPull D.M β) = y β) :
    (∑ A ∈ basesIn D.T D.n J, (basisWeight χ ρ A : ℂ) * ∏ α ∈ A, x α) =
      ∑ L ∈ D.levis, ∑ J' ∈ D.above L J, (descentD D.aG D.aR D.aM L : ℂ) *
        ∑ B ∈ basesIn (D.lower L) D.n J', (basisWeight ψ τ B : ℂ) * ∏ β ∈ B, y β := by
  let w (B : Finset (K → ℤ)) := (descentD D.aG D.aR D.aM (liftLevi D.aR D.b B) : ℂ) *
    ((basisWeight ψ τ B : ℂ) * ∏ β ∈ B, y β)
  have hd := fun A (hA : A ∈ basesIn D.T D.n J) => (h.weight (mem_basesIn.mp hA).1).1
  refine Eq.trans ?_ ((D.sum_lifts J hd w).trans ?_)
  · refine Finset.sum_congr rfl fun A hA => ?_
    rw [(h.weight (mem_basesIn.mp hA).1).2, Complex.ofReal_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun B hB => ?_
    obtain ⟨hs, hi, he⟩ := mem_rootLifts.mp hB
    have hp : (∏ α ∈ A, x α) = ∏ β ∈ B, y β := by
      rw [← he, Finset.prod_image hi]
      exact Finset.prod_congr rfl fun β hb => hy β (hs hb)
    rw [Complex.ofReal_mul, hp, mul_assoc]
  · refine Finset.sum_congr rfl fun L hL => Finset.sum_congr rfl fun J' _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun B hB => ?_
    unfold w
    rw [(D.basis_image hL (mem_basesIn.mp hB).1).1]

variable {F : Type v} [Field F] [ValuativeRel F] [TopologicalSpace F]
  [IsNonarchimedeanLocalField F] [CharZero F] [Fintype I]

/-- Near one, the rational logarithmic factor of the restriction
`integralPull M β` at `a` equals that of `β` at `torusMap M a`. -/
lemma rationalLog_torusMap (M : K → I → ℤ) (N : ℕ) (hN : 0 < N) (β : K → ℤ) :
    ∀ᶠ a : Torus F I in 𝓝 1,
      rationalLog F N (integralPull M β) a = rationalLog F N β (torusMap M a) := by
  have hc : Continuous (torusMap (F := F) M) := by
    apply continuous_pi
    intro k
    change Continuous (fun a : Torus F I => ∏ i, a i ^ M k i)
    fun_prop
  have ht : Tendsto (torusMap (F := F) M) (𝓝 1) (𝓝 1) := by simpa using hc.tendsto 1
  obtain ⟨hp, _, _, he, _⟩ := powerChart F I N hN
  have he' := (powerChart F K N hN).2.2.2.1 β
  rw [← hp, eventually_map]
  filter_upwards [he (integralPull M β), ht.eventually he'] with a ha hb
  unfold rationalLog rationalBase
  rw [map_pow, ha, hb, eval_torusMap]
  rfl

/-- The scalar induction formula of MW II.3.10, pointwise for integral roots and
near one for roots with a common positive denominator. -/
theorem classInduction : ClassInductionStatement.{u,v} := by
  intro E _ _ _ I K _ _ D χ ψ c ρ τ h J F _ _ _ _ _
  let logFactor {ι : Type} [Fintype ι] (a : Torus F ι) (α : ι → ℤ) : ℂ :=
    Real.log (residueNormalizedAbsoluteValue F ((eval α a : F) - (eval α a : F)⁻¹))
  constructor
  · intro a
    simp only [classSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    apply h.weighted J (logFactor a) (logFactor (torusMap D.M a))
    intro β _
    unfold logFactor
    rw [eval_torusMap]
    rfl
  · intro N hN
    filter_upwards [(eventually_all_finset D.S).mpr
      (fun β _ => rationalLog_torusMap (F := F) D.M N hN β)] with a ha
    simp only [rationalClassSum, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
    exact h.weighted J (fun α => rationalLog F N α a)
      (fun β => rationalLog F N β (torusMap D.M a)) ha

end Langlands.Stabilization.Local.Weighted.Expansions

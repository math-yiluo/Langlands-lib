import Langlands.Representation.RealReductive.CartanTraceDifferential
import Langlands.Representation.RealReductive.CompactCartanExponentialProof
import Langlands.Representation.RealReductive.CompactCartanRootOperators

/-! # Cartan characters of differentiable compact types -/

noncomputable section
set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {V : Type w} [AddCommGroup V] [Module ℂ V]
  {σ : Representation ℂ R.maximalCompact V} {δ : R.kAlgebra →ₗ⁅ℂ⁆ Module.End ℂ V}
  {ν : 𝔱 →ₗ[ℝ] ℂ}

/-- The compact Cartan subgroup embeds in the maximal compact subgroup by exponential
surjectivity and containment of the Cartan algebra in the compact algebra. -/
def compactCartanToMaximalCompact (R : RealReductiveGroup A G)
    {𝔱 : LieSubalgebra ℝ R.lieAlgebra} (ht : R.IsCompactCartan 𝔱) :
    R.compactCartanSubgroup 𝔱 →* R.maximalCompact :=
  Subgroup.inclusion (by
    intro b hb
    obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 ht ⟨b, hb⟩
    change R.exp (X : R.lieAlgebra) = b at hX
    rw [← hX]
    exact R.exp_mem_maximalCompact (ht.2 X.property))

theorem continuous_compactCartanToMaximalCompact (ht : R.IsCompactCartan 𝔱) :
    Continuous (R.compactCartanToMaximalCompact ht) :=
  continuous_subtype_val.subtype_mk _

/-- The group exponential acts on a differential weight vector by the exponentiated weight. -/
theorem IsKTypeDifferential.exp_apply_of_mem_weight (hσ : R.IsKTypeDifferential σ δ)
    (ht : R.IsCompactCartan 𝔱) {x : V} (hx : x ∈ R.compactCartanKWeightSpace ht δ ν)
    (X : 𝔱) (k : R.maximalCompact) (hk : (k : G) = R.exp (X : R.lieAlgebra)) :
    σ k x = Complex.exp (ν X) • x := by
  let γ := R.maximalCompactOneParameter (ht.2 X.property)
  let Y : R.kAlgebra := R.complexCartanInKEquiv ht (R.complexCartanOne X)
  have htγ : R.IsPairTangent γ Y := R.isPairTangent_maximalCompactOneParameter (ht.2 X.property)
  have hγ (s t : ℝ) : γ (s + t) = γ s * γ t := Subtype.ext (R.exp_add_smul X s t)
  have h1 : γ 1 = k := by
    apply Subtype.ext
    change R.exp ((1 : ℝ) • (X : R.lieAlgebra)) = (k : G)
    rw [one_smul, hk]
  have hY : δ Y x = ν X • x := (R.mem_compactCartanKWeightSpace ht).mp hx X
  rw [← sub_eq_zero, ← Module.forall_dual_apply_eq_zero_iff ℂ]
  intro ℓ
  let f (t : ℝ) := ℓ (σ (γ t) x)
  have hd (t : ℝ) : HasDerivAt f (ν X * f t) t := by
    simpa only [hY, map_smul, smul_eq_mul] using hasDerivAt_trace_curve hσ htγ hγ ℓ t x
  let g (t : ℝ) := Complex.exp ((t : ℂ) * -ν X) * f t
  have hg (t : ℝ) : HasDerivAt g 0 t := by
    have he : HasDerivAt (fun s : ℝ => Complex.exp ((s : ℂ) * -ν X))
        (Complex.exp ((t : ℂ) * -ν X) * (1 * -ν X)) t :=
      ((hasDerivAt_id t).ofReal_comp.mul_const (-ν X)).cexp
    convert he.mul (hd t) using 1
    ring
  have heq : g 1 = g 0 := is_const_of_deriv_eq_zero (fun r => (hg r).differentiableAt)
    (fun r => (hg r).deriv) 1 0
  have hc : Complex.exp (-ν X) * ℓ (σ k x) = ℓ x := by
    simpa [g, f, h1, htγ.1] using heq
  rw [map_sub, map_smul, smul_eq_mul, ← hc, ← mul_assoc, ← Complex.exp_add,
    add_neg_cancel, Complex.exp_zero, one_mul, sub_self]

/-- Every occurring compact Cartan weight integrates to a continuous character. -/
theorem IsKTypeDifferential.isAnalyticallyIntegral_of_weight (hσ : R.IsKTypeDifferential σ δ)
    (ht : R.IsCompactCartan 𝔱) (hν : R.compactCartanKWeightSpace ht δ ν ≠ ⊥) :
    R.IsAnalyticallyIntegral 𝔱 ν := by
  obtain ⟨x, hx, hx0⟩ := (Submodule.ne_bot_iff _).mp hν
  obtain ⟨ℓ, hℓ⟩ := Module.Projective.exists_dual_eq_one ℂ hx0
  let i := R.compactCartanToMaximalCompact ht
  let f (b : R.compactCartanSubgroup 𝔱) := ℓ (σ (i b) x)
  have hs (b : R.compactCartanSubgroup 𝔱) : σ (i b) x = f b • x := by
    obtain ⟨X, hX⟩ := compactCartanExponential R 𝔱 ht b
    unfold f
    rw [hσ.exp_apply_of_mem_weight ht hx X (i b) hX.symm, map_smul, hℓ, smul_eq_mul, mul_one]
  let χ : R.compactCartanSubgroup 𝔱 →* ℂ :=
    { toFun := f
      map_one' := by simp [f, hℓ]
      map_mul' := by
        intro b c
        change ℓ (σ (i (b * c)) x) = f b * f c
        rw [map_mul, map_mul, Module.End.mul_apply, hs c, map_smul, map_smul, smul_eq_mul, mul_comm] }
  refine ⟨χ.toHomUnits, Units.isEmbedding_val₀.continuous_iff.mpr
    ((hσ.1 x ℓ).comp (continuous_compactCartanToMaximalCompact ht)), ?_⟩
  intro X b hb
  change ℓ (σ (i b) x) = Complex.exp (ν X)
  rw [hσ.exp_apply_of_mem_weight ht hx X (i b) hb, map_smul, hℓ, smul_eq_mul, mul_one]

end Langlands.RealReductive.RealReductiveGroup

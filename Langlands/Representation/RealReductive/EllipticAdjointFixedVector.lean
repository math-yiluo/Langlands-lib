import Langlands.Representation.RealReductive.CartanDecompositionProof
import Langlands.Representation.RealReductive.Pair
import Langlands.Representation.RealReductive.PolarFactors
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.Regular

/-!
# At an elliptic regular element of `K`, `Ad(k)` fixes no non-zero vector of `𝔭`

Let `G` have `⁰G = G` and let `k ∈ K` be elliptic regular: its centralizer in `G` is compact.
If `Ad(k) X = X` for some `X ∈ 𝔭`, then `k` commutes with every `exp(t X)`, so the one-parameter
group `t ↦ exp(t X)` lies in that compact centralizer. Its Cartan coordinates
(`cartanDecomposition`) are `(1, t X)`, and the continuous function `g ↦ ⟨X, 𝔭-coordinate of g⟩`
takes the values `t ⟨X, X⟩` on it, for the positive definite trace form. Boundedness on the
compact centralizer forces `⟨X, X⟩ = 0`, so `X = 0`
(`eq_zero_of_maximalCompactAdjoint_eq_self`).
-/

noncomputable section

attribute [local instance 100] LieRing.ofAssociativeRing

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- For `X ∈ 𝔭` and `t ∈ ℝ`, the Cartan coordinates of `exp(t X)` are `(1, t X)`. -/
theorem cartan_symm_exp_smul {Φ : (R.maximalCompact × R.pSpace) ≃ₜ G}
    (hΦ : ⇑Φ = R.cartanMap) (X : R.pSpace) (t : ℝ) :
    Φ.symm (R.exp ((t • X : R.pSpace) : R.lieAlgebra)) = (1, t • X) := by
  rw [Homeomorph.symm_apply_eq, hΦ, cartanMap_apply, OneMemClass.coe_one, one_mul]

/-- **At an elliptic regular `k ∈ K`, `Ad(k)` fixes no non-zero vector of `𝔭`**, when
`⁰G = G`. -/
theorem eq_zero_of_maximalCompactAdjoint_eq_self (hG : R.zeroGroup = ⊤) (k : R.maximalCompact)
    (hk : R.IsEllipticRegular (k : G)) {X : R.lieAlgebra} (hX : X ∈ R.pSpace)
    (hkX : R.maximalCompactAdjoint k X = X) : X = 0 := by
  by_contra hX0
  obtain ⟨Φ, hΦ⟩ := (cartanDecomposition 𝔸 G R).1
  let ℓ₀ : 𝔸 →ₗ[ℝ] ℝ := involutionTraceForm R.dagger (X : 𝔸)
  have hℓ₀ : Continuous ℓ₀ := IsModuleTopology.continuous_of_linearMap ℓ₀
  let F : G → ℝ := fun g => ℓ₀ (((Φ.symm g).2 : R.lieAlgebra) : 𝔸)
  have hF : Continuous F := hℓ₀.comp (continuous_subtype_val.comp
    (continuous_subtype_val.comp (continuous_snd.comp Φ.symm.continuous)))
  obtain ⟨M, hM⟩ := (hk.2.image hF).bddAbove
  have hpos : 0 < ℓ₀ (X : 𝔸) :=
    involutionTraceForm_self_pos R.dagger_isPositive (fun h => hX0 (Subtype.ext h))
  set t : ℝ := (M + 1) / ℓ₀ (X : 𝔸) with ht
  have hmem : R.exp (t • X) ∈
      ((Subgroup.centralizer ({(k : G)} : Set G) ⊓ R.zeroGroup : Subgroup G) : Set G) := by
    refine ⟨?_, by rw [hG]; exact Subgroup.mem_top _⟩
    show R.exp (t • X) ∈ Subgroup.centralizer ({(k : G)} : Set G)
    rw [Subgroup.mem_centralizer_iff]
    intro h hh
    rw [Set.mem_singleton_iff] at hh
    subst hh
    have hc := R.exp_adjoint_eq (k : G) (t • X)
    rw [map_smul, show R.adjoint (k : G) X = X from hkX] at hc
    calc (k : G) * R.exp (t • X) = (k : G) * R.exp (t • X) * (k : G)⁻¹ * k := by group
      _ = R.exp (t • X) * k := by rw [← hc]
  have h1 := hM (Set.mem_image_of_mem F hmem)
  have h2 : F (R.exp (t • X)) = t * ℓ₀ (X : 𝔸) := by
    have hc := cartan_symm_exp_smul R hΦ ⟨X, hX⟩ t
    change ℓ₀ (((Φ.symm (R.exp ((t • (⟨X, hX⟩ : R.pSpace) : R.pSpace) : R.lieAlgebra))).2 :
      R.lieAlgebra) : 𝔸) = _
    rw [hc]
    change ℓ₀ (t • (X : 𝔸)) = _
    rw [map_smul, smul_eq_mul]
  rw [h2, ht, div_mul_cancel₀ _ hpos.ne'] at h1
  linarith

end Langlands.RealReductive.RealReductiveGroup

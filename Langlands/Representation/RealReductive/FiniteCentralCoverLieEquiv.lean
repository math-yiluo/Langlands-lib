import Langlands.Analysis.OneParameterExponential
import Langlands.Representation.Archimedean.FiniteCoverExponential
import Langlands.Representation.RealReductive.AdjointExponential
import Langlands.Representation.RealReductive.ProductExpChart
import Langlands.Representation.RealReductive.CompactCartanIntegralCover

noncomputable section
set_option autoImplicit false

open Filter Topology Langlands.LinearLieGroup Langlands.Analysis.OneParameter

namespace Langlands.RealReductive

attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
attribute [local instance 100] LieRing.ofAssociativeRing

section
variable {A : Type*} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type*} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)
  {B : Type*} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type*} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] (S : RealReductiveGroup B H)

namespace RealReductiveGroup

/-- Continuous one-parameter subgroups have generators in the real Lie algebra. -/
theorem exists_generator (f : ℝ → G) (hf : Continuous f) (h0 : f 0 = 1)
    (ha : ∀ s t, f (s + t) = f s * f t) :
    ∃ X : R.lieAlgebra, ∀ t : ℝ, f t = R.exp (t • X) := by
  let M (t : ℝ) := (R.toUnits (f t) : A)
  have hc : Continuous M := Units.continuous_val.comp (R.isEmbedding.continuous.comp hf)
  obtain ⟨X, hX, -⟩ := exists_exp_of_continuous_add_mul M hc (by simp [M, h0])
    (fun s t => by simp [M, ha])
  have hx : X ∈ R.lieAlgebra := R.mem_lieAlgebra.mpr fun t => ⟨f t, hX t⟩
  refine ⟨⟨X, hx⟩, fun t => R.toUnits_injective (Units.ext ?_)⟩
  rw [R.coe_toUnits_exp]
  exact hX t

theorem generator_unique {X Y : R.lieAlgebra}
    (h : ∀ t : ℝ, R.exp (t • X) = R.exp (t • Y)) : X = Y := by
  have hd (Z : R.lieAlgebra) : HasDerivAt (fun t : ℝ => (R.toUnits (R.exp (t • Z)) : A))
      (Z : A) 0 := by
    simp only [R.coe_toUnits_exp]
    simpa using hasDerivAt_exp_smul_const (𝕂 := ℝ) (Z : A) 0
  have hx := hd X
  simp only [h] at hx
  exact Subtype.ext (hx.unique (hd Y))

private theorem tendsto_exp_product_pow (X Y : R.lieAlgebra) :
    Tendsto (fun n : ℕ => (R.exp ((n : ℝ)⁻¹ • X) * R.exp ((n : ℝ)⁻¹ • Y)) ^ n) atTop
      (𝓝 (R.exp (X + Y))) := by
  have he : IsEmbedding (fun x : G => (R.toUnits x : A)) :=
    Units.isOpenEmbedding_val.isEmbedding.comp R.isEmbedding
  rw [he.tendsto_nhds_iff]
  simpa only [Function.comp_def, map_pow, map_mul, Units.val_pow_eq_pow_val, Units.val_mul,
    R.coe_toUnits_exp] using!
    tendsto_exp_mul_exp_pow (X : A) (Y : A)

end RealReductiveGroup

namespace IsFiniteCentralCover
variable {p : H →* G} (hp : IsFiniteCentralCover p)

include hp in
private theorem exists_linear_map : ∃ D : S.lieAlgebra →ₗ[ℝ] R.lieAlgebra,
    ∀ X, p (S.exp X) = R.exp (D X) := by
  have hc := hp.isLocalHomeomorph.continuous
  have hex (X : S.lieAlgebra) : ∃ Y : R.lieAlgebra, ∀ t : ℝ, p (S.exp (t • X)) = R.exp (t • Y) :=
    R.exists_generator _ (hc.comp (S.continuous_exp.comp (continuous_id.smul continuous_const)))
      (by simp [S.exp_zero]) (fun s t => by rw [S.exp_add_smul, map_mul])
  choose D hD using hex
  have hadd (X Y : S.lieAlgebra) : D (X + Y) = D X + D Y := by
    let : T2Space G := R.t2Space
    apply R.generator_unique
    intro t
    rw [← hD, smul_add, smul_add]
    have h := (hc.tendsto _).comp (S.tendsto_exp_product_pow (t • X) (t • Y))
    simp only [Function.comp_def, map_pow, map_mul, smul_smul, hD] at h
    have h' := R.tendsto_exp_product_pow (t • D X) (t • D Y)
    simp only [smul_smul] at h'
    exact tendsto_nhds_unique h h'
  have hsmul (s : ℝ) (X : S.lieAlgebra) : D (s • X) = s • D X := by
    apply R.generator_unique
    intro t
    rw [← hD, smul_smul, hD, smul_smul]
  refine ⟨⟨⟨D, hadd⟩, hsmul⟩, fun X => ?_⟩
  simpa only [one_smul] using! hD X 1

private theorem map_adjoint (D : S.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X, p (S.exp X) = R.exp (D X)) (g : H) (X : S.lieAlgebra) :
    D (S.adjoint g X) = R.adjoint (p g) (D X) := by
  apply R.generator_unique
  intro t
  rw [← map_smul, ← hD, ← map_smul, S.exp_adjoint_eq, map_mul, map_mul, map_inv, hD,
    map_smul, ← map_smul (R.adjoint _), R.exp_adjoint_eq]

private theorem map_bracket (D : S.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X, p (S.exp X) = R.exp (D X)) (X Y : S.lieAlgebra) :
    D ⁅X, Y⁆ = ⁅D X, D Y⁆ := by
  have h := D.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0
    (S.hasDerivAt_adjoint_exp_smul_apply X Y 0)
  have h' := R.hasDerivAt_adjoint_exp_smul_apply (D X) (D Y) 0
  change HasDerivAt (fun t : ℝ => D (S.adjoint (S.exp (t • X)) Y))
    (D ⁅X, S.adjoint (S.exp ((0 : ℝ) • X)) Y⁆) 0 at h
  simp only [map_adjoint R S D hD, hD, map_smul, zero_smul, S.exp_zero, R.exp_zero] at h h'
  simpa using h.unique h'

include hp in
private theorem bijective (D : S.lieAlgebra →ₗ[ℝ] R.lieAlgebra)
    (hD : ∀ X, p (S.exp X) = R.exp (D X)) : Function.Bijective D := by
  constructor
  · intro X Y hXY
    let base : C(ℝ, G) := ⟨fun t => R.exp (t • D Y),
      R.continuous_exp.comp (continuous_id.smul continuous_const)⟩
    let line (Z : S.lieAlgebra) : C(ℝ, H) := ⟨fun t => S.exp (t • Z),
      S.continuous_exp.comp (continuous_id.smul continuous_const)⟩
    have h := hp.isCoveringMap.existsUnique_continuousMap_lifts base 0 1
      (by change p 1 = R.exp ((0 : ℝ) • D Y); simp [R.exp_zero])
    have he : line X = line Y := h.unique
      ⟨by simp [line, S.exp_zero], by ext t; simp [line, base, hD, hXY]⟩
      ⟨by simp [line, S.exp_zero], by ext t; simp [line, base, hD]⟩
    exact S.generator_unique fun t => DFunLike.congr_fun he t
  · intro Y
    have hc : Continuous (fun t : ℝ => R.coverExp p (t • Y)) :=
      (R.continuous_coverExp p hp).comp (continuous_id.smul continuous_const)
    obtain ⟨X, hX⟩ := S.exists_generator _ hc (by simp [R.coverExp_zero p hp])
      (fun s t => by
        rw [add_smul]
        exact R.coverExp_add_of_commute p hp ((Commute.refl (Y : A)).smul_left s |>.smul_right t))
    refine ⟨X, R.generator_unique fun t => ?_⟩
    rw [← map_smul, ← hD, ← hX, R.project_coverExp p hp]

/-- The Lie equivalence induced by a finite central covering, characterized on exponentials. -/
def lieEquiv (hp : IsFiniteCentralCover p) : S.lieAlgebra ≃ₗ⁅ℝ⁆ R.lieAlgebra :=
  let D := (exists_linear_map R S hp).choose
  let hD := (exists_linear_map R S hp).choose_spec
  { LinearEquiv.ofBijective D (bijective R S hp D hD) with
    map_lie' := map_bracket R S D hD _ _ }

theorem map_exp (hp : IsFiniteCentralCover p) (X : S.lieAlgebra) :
    p (S.exp X) = R.exp (hp.lieEquiv R S X) :=
  (exists_linear_map R S hp).choose_spec X

theorem lieEquiv_adjoint (hp : IsFiniteCentralCover p) (g : H) (X : S.lieAlgebra) :
    hp.lieEquiv R S (S.adjoint g X) = R.adjoint (p g) (hp.lieEquiv R S X) :=
  map_adjoint R S (hp.lieEquiv R S).toLinearEquiv.toLinearMap (hp.map_exp R S) g X

end IsFiniteCentralCover
namespace RealReductiveGroup

theorem mem_realKAlgebra_iff_exp_smul {X : R.lieAlgebra} :
    X ∈ R.realKAlgebra ↔ ∀ t : ℝ, R.exp (t • X) ∈ R.maximalCompact := by
  refine ⟨fun h t => R.exp_mem_maximalCompact (R.realKAlgebra.smul_mem t h), fun h => ?_⟩
  let f : ℝ → A := fun t => R.toUnits (R.exp (t • X))
  have hf : HasDerivAt f (X : A) 0 := by
    simp only [f, R.coe_toUnits_exp]
    simpa using! hasDerivAt_exp_smul_const (𝕂 := ℝ) (X : A) 0
  have hd : HasDerivAt (fun t => R.dagger (f t)) (R.dagger (X : A)) 0 :=
    R.dagger.linear.toContinuousLinearMap.hasFDerivAt.comp_hasDerivAt 0 hf
  have he : (fun t => R.dagger (f t) * f t) = fun _ => (1 : A) :=
    funext fun t => (R.mem_maximalCompact_iff_dagger_mul_self _).mp (h t)
  have hm := hd.fun_mul hf
  have h0 : f 0 = 1 := by simp [f]
  have h1 : R.dagger.linear 1 = 1 := R.dagger.map_one
  rw [he, h0, h1, mul_one, one_mul] at hm
  exact R.mem_realKAlgebra.mpr
    (eq_neg_of_add_eq_zero_left (hm.unique (hasDerivAt_const (0 : ℝ) (1 : A))))

end RealReductiveGroup

end

namespace IsCompactCartanCover

universe u v
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  {B : Type u} [Ring B] [Algebra ℝ B] [FiniteDimensional ℝ B]
  [TopologicalSpace B] [IsModuleTopology ℝ B] {H : Type v} [Group H] [TopologicalSpace H]
  [IsTopologicalGroup H] {S : RealReductiveGroup B H}

variable {𝔱 : LieSubalgebra ℝ R.lieAlgebra} {𝔰 : LieSubalgebra ℝ S.lieAlgebra}
  {p : H →* G} {e : 𝔰 ≃ₗ[ℝ] 𝔱} (hp : IsCompactCartanCover R S 𝔱 𝔰 p e)

include hp

theorem lieEquiv_apply (X : 𝔰) : hp.1.lieEquiv R S (X : S.lieAlgebra) = (e X : R.lieAlgebra) := by
  apply R.generator_unique
  intro t
  rw [← map_smul, ← hp.1.map_exp]
  have h := hp.2.2 (t • X)
  rw [map_smul] at h
  exact h

theorem lieEquiv_mem_realKAlgebra_iff (X : S.lieAlgebra) :
    hp.1.lieEquiv R S X ∈ R.realKAlgebra ↔ X ∈ S.realKAlgebra := by
  rw [R.mem_realKAlgebra_iff_exp_smul, S.mem_realKAlgebra_iff_exp_smul]
  exact forall_congr' fun t => by rw [← map_smul, ← hp.1.map_exp, ← hp.2.1, Subgroup.mem_comap]

end IsCompactCartanCover
end Langlands.RealReductive

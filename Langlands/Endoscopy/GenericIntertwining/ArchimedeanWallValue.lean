import Langlands.Endoscopy.GenericIntertwining.ArchimedeanWallRegularity
import Langlands.Analysis.FrechetClosedGraphLift
import Mathlib.Analysis.InnerProductSpace.Basic

/-! # Inverse values of a pair of meromorphic wall operators -/

noncomputable section
set_option autoImplicit false

open Filter Function Topology
open scoped InnerProductSpace ComplexConjugate

namespace Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

variable {E F : Type*} [AddCommGroup E] [Module ℂ E] [AddCommGroup F] [Module ℂ F]
  {H K : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  [NormedAddCommGroup K] [InnerProductSpace ℂ K]
  {a : ℂ} {l : Filter ℂ} {A : ℂ → E →ₗ[ℂ] F} {B : ℂ → F →ₗ[ℂ] E}
  {c d m : ℂ → ℂ}

/-- Replace the value of a possibly singular family at just one point. -/
def fill (A : ℂ → E →ₗ[ℂ] F) (a : ℂ) (T : E →ₗ[ℂ] F) : ℂ → E →ₗ[ℂ] F :=
  update A a T

@[simp] theorem fill_same (T : E →ₗ[ℂ] F) : fill A a T a = T := update_self _ _ _

theorem fill_ne (T : E →ₗ[ℂ] F) {z : ℂ} (hz : z ≠ a) : fill A a T z = A z :=
  update_of_ne hz _ _

/-- Weak regularity in the target and norm analyticity after embedding. -/
def Regular [TopologicalSpace F] (k : F →L[ℂ] K) (A : ℂ → E →ₗ[ℂ] F) (a : ℂ)
    (T : E →ₗ[ℂ] F) : Prop :=
  ∀ x, AnalyticAt ℂ (fun z => k (fill A a T z x)) a ∧
    ∀ L : F →L[ℂ] ℂ, AnalyticAt ℂ (fun z => L (fill A a T z x)) a

section Regular

variable [TopologicalSpace F] {k : F →L[ℂ] K} {T : E →ₗ[ℂ] F}

theorem Regular.tendsto (hr : Regular k A a T) (hl : l ≤ 𝓝[≠] a) (x : E) :
    Tendsto (fun z => k (A z x)) l (𝓝 (k (T x))) := by
  have h := (hr x).1.continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)
  rw [fill_same] at h
  apply h.congr'
  filter_upwards [hl self_mem_nhdsWithin] with z hz using by rw [fill_ne T hz]

theorem Regular.unique (hr : Regular k A a T) (hk : Injective k) {S : E →ₗ[ℂ] F}
    (hs : Regular k A a S) : T = S := by
  ext x
  exact hk (tendsto_nhds_unique (hr.tendsto le_rfl x) (hs.tendsto le_rfl x))

end Regular

section Construction

variable [UniformSpace E] [UniformSpace F] [IsUniformAddGroup F]
  [PolynormableSpace ℂ F] [CompleteSpace F] [CompleteSpace K]
  {j : E →L[ℂ] H} {k : F →L[ℂ] K}

private theorem exists_regular (hk : Injective k) [l.NeBot] (hl : l ≤ 𝓝[≠] a)
    (hA : ∀ x, HasPoleBound (fun z => A z x) a)
    (hb : ∀ᶠ z in l, ∀ x, ‖k (A z x)‖ = ‖j x‖) :
    ∃ T, Regular k A a T ∧ ∀ x, ‖k (T x)‖ = ‖j x‖ := by
  choose f he hweak han using fun x => (hA x).remove k hk hl
    (C := ‖j x‖) (hb.mono fun z hz => (hz x).le)
  have ht (x : E) : Tendsto (fun z => k (A z x)) l (𝓝 (k (f x a))) := by
    apply ((han x).continuousAt.tendsto.mono_left (hl.trans nhdsWithin_le_nhds)).congr'
    filter_upwards [(he x).filter_mono hl] with z hz using congrArg k hz
  let T : E →ₗ[ℂ] F :=
    { toFun := fun x => f x a
      map_add' := fun x y => hk (by
        rw [map_add]
        exact tendsto_nhds_unique_of_eventuallyEq (ht (x+y)) ((ht x).add (ht y))
          (Eventually.of_forall fun z => by simp only [map_add]))
      map_smul' := fun r x => hk (by
        rw [map_smul, RingHom.id_apply]
        exact tendsto_nhds_unique_of_eventuallyEq (ht (r • x)) ((ht x).const_smul r)
          (Eventually.of_forall fun z => by simp only [map_smul])) }
  refine ⟨T, fun x => ?_, fun x => tendsto_nhds_unique_of_eventuallyEq (ht x).norm
    tendsto_const_nhds (hb.mono fun z hz => hz x)⟩
  have h : f x =ᶠ[𝓝 a] fun z => fill A a T z x := by
    apply (eventually_nhdsWithin_iff.mp (he x)).mono
    intro z hz
    change f x z = fill A a T z x
    by_cases hz' : z = a
    · rw [hz', fill_same]
      rfl
    rw [fill_ne T hz']
    exact hz hz'
  exact ⟨(han x).congr (h.fun_comp k), fun L => (hweak x L).congr (h.fun_comp L)⟩

end Construction

/-- Two maps compose to the same multiple of the identity in both orders. -/
def ProductScalar (A : E →ₗ[ℂ] F) (B : F →ₗ[ℂ] E) (m : ℂ) : Prop :=
  (∀ x, B (A x) = m • x) ∧ ∀ y, A (B y) = m • y

/-- Adjointness for the inner products from the two fixed Hilbert pictures. -/
def Paired (j : E →ₗ[ℂ] H) (k : F →ₗ[ℂ] K) (A : E →ₗ[ℂ] F) (B : F →ₗ[ℂ] E) : Prop :=
  ∀ x y, ⟪k (A x), k y⟫_ℂ = ⟪j x, j (B y)⟫_ℂ

section Algebra

variable {S : E →ₗ[ℂ] F} {T : F →ₗ[ℂ] E} {u v r : ℂ} {j : E →ₗ[ℂ] H} {k : F →ₗ[ℂ] K}

theorem ProductScalar.rescale (h : ProductScalar S T r) (hs : u * v * r = 1) :
    LeftInverse (v • T : F →ₗ[ℂ] E) (u • S : E →ₗ[ℂ] F) ∧
      RightInverse (v • T : F →ₗ[ℂ] E) (u • S : E →ₗ[ℂ] F) := by
  constructor
  · intro x
    simp only [LinearMap.smul_apply, map_smul, h.1, smul_smul, ← mul_assoc, hs,
      one_smul]
  · intro y
    simp only [LinearMap.smul_apply, map_smul, h.2, smul_smul, ← mul_assoc, mul_comm v u, hs,
      one_smul]

theorem Paired.rescale (h : Paired j k S T) (hs : v = conj u) :
    Paired j k (u • S) (v • T) := by
  intro x y
  rw [LinearMap.smul_apply, LinearMap.smul_apply, map_smul, map_smul, inner_smul_left,
    inner_smul_right, hs, h]

theorem Paired.symm (h : Paired j k S T) : Paired k j T S := by
  intro y x
  simpa only [inner_conj_symm] using congrArg (conj : ℂ → ℂ) (h x y).symm

theorem Paired.isometry (h : Paired j k S T) (hi : LeftInverse T S) (x : E) :
    ‖k (S x)‖ = ‖j x‖ := by
  have he := h x (S x)
  rw [hi x, inner_self_eq_norm_sq_to_K, inner_self_eq_norm_sq_to_K] at he
  exact (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp (by exact_mod_cast he)

end Algebra

section Passage

variable [TopologicalSpace E] [TopologicalSpace F] {j : E →L[ℂ] H} {k : F →L[ℂ] K}
  {S : E →ₗ[ℂ] F} {T : F →ₗ[ℂ] E}

/-- On an approach of isometries regular specialization commutes with varying inputs
converging only in the Hilbert picture. -/
theorem Regular.vary (hS : Regular k A a S) (hl : l ≤ 𝓝[≠] a)
    (hiso : ∀ᶠ z in l, ∀ x, ‖k (A z x)‖ = ‖j x‖) {u : ℂ → E} {v : E}
    (hu : Tendsto (fun z => j (u z)) l (𝓝 (j v))) :
    Tendsto (fun z => k (A z (u z))) l (𝓝 (k (S v))) := by
  have hd : Tendsto (fun z => k (A z (u z)) - k (A z v)) l (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    have h := (tendsto_sub_nhds_zero_iff.mpr hu).norm
    rw [norm_zero] at h
    apply h.congr'
    filter_upwards [hiso] with z hz
    simp only [← map_sub, hz]
  simpa only [zero_add, sub_add_cancel] using hd.add (hS.tendsto hl v)

theorem Regular.leftInverse (hS : Regular k A a S) (hT : Regular j B a T)
    (hj : Injective j) [l.NeBot] (hl : l ≤ 𝓝[≠] a)
    (hiso : ∀ᶠ z in l, ∀ y, ‖j (B z y)‖ = ‖k y‖)
    (hi : ∀ᶠ z in l, LeftInverse (B z) (A z)) : LeftInverse T S := by
  intro x
  apply hj
  refine tendsto_nhds_unique_of_eventuallyEq (hT.vary hl hiso (hS.tendsto hl x))
    tendsto_const_nhds ?_
  filter_upwards [hi] with z hz using congrArg j (hz x)

end Passage

section Specialize

variable [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
  [PolynormableSpace ℂ E] [PolynormableSpace ℂ F] [CompleteSpace E] [CompleteSpace F]
  [CompleteSpace H] [CompleteSpace K] {j : E →L[ℂ] H} {k : F →L[ℂ] K}

/-- Normalize a pair of opposite families. The product and the adjoint identity
are required only for the unnormalized families. -/
theorem specialize (hj : Injective j) (hk : Injective k) [l.NeBot] (hl : l ≤ 𝓝[≠] a)
    (hA : ∀ x, HasPoleBound (fun z => A z x) a) (hB : ∀ y, HasPoleBound (fun z => B z y) a)
    (hc : MeromorphicAt c a) (hd : MeromorphicAt d a)
    (hp : ∀ᶠ z in 𝓝[≠] a, ProductScalar (A z) (B z) (m z))
    (hn : ∀ᶠ z in 𝓝[≠] a, c z * d z * m z = 1)
    (hadj : ∀ᶠ z in l, Paired j.toLinearMap k.toLinearMap (A z) (B z))
    (hconj : ∀ᶠ z in l, d z = conj (c z)) :
    (∀ᶠ z in 𝓝[≠] a, LeftInverse ((d • B) z) ((c • A) z) ∧
      RightInverse ((d • B) z) ((c • A) z)) ∧
    ∃ e : E ≃ₗ[ℂ] F, Regular k (c • A) a e.toLinearMap ∧
      Regular j (d • B) a e.symm.toLinearMap ∧ (∀ x, ‖k (e x)‖ = ‖j x‖) ∧
      ∀ y, ‖j (e.symm y)‖ = ‖k y‖ := by
  have hi : ∀ᶠ z in 𝓝[≠] a, LeftInverse ((d • B) z) ((c • A) z) ∧
      RightInverse ((d • B) z) ((c • A) z) := by
    filter_upwards [hp, hn] with z hz hs using hz.rescale hs
  have he : ∀ᶠ z in l, (∀ x, ‖k ((c • A) z x)‖ = ‖j x‖) ∧
      ∀ y, ‖j ((d • B) z y)‖ = ‖k y‖ := by
    filter_upwards [hi.filter_mono hl, hadj, hconj] with z hz h hs
    have h' := h.rescale hs
    exact ⟨h'.isometry hz.1, h'.symm.isometry hz.2⟩
  obtain ⟨S, hS, hSn⟩ := exists_regular (A := c • A) hk hl (fun x => (hA x).smul hc)
    (he.mono fun _ h => h.1)
  obtain ⟨T, hT, hTn⟩ := exists_regular (A := d • B) hj hl (fun y => (hB y).smul hd)
    (he.mono fun _ h => h.2)
  have h₁ := hS.leftInverse hT hj hl (he.mono fun _ h => h.2)
    ((hi.filter_mono hl).mono fun _ h => h.1)
  have h₂ := hT.leftInverse hS hk hl (he.mono fun _ h => h.1)
    ((hi.filter_mono hl).mono fun _ h => h.2)
  exact ⟨hi, ⟨S, T, h₁, h₂⟩, hS, hT, hSn, hTn⟩

end Specialize

/-- An isometry for the auxiliary norms is continuous for the Fréchet topologies
when the map already takes values in the smaller space. -/
theorem continuous_of_isometry
    [Module ℝ E] [Module ℝ F] [IsScalarTower ℝ ℂ E] [IsScalarTower ℝ ℂ F]
    [UniformSpace E] [UniformSpace F] [IsUniformAddGroup E] [IsUniformAddGroup F]
    [ContinuousSMul ℝ E] [ContinuousSMul ℝ F] [LocallyConvexSpace ℝ E] [LocallyConvexSpace ℝ F]
    [FirstCountableTopology E] [FirstCountableTopology F]
    [CompleteSpace E] [CompleteSpace F] [T2Space E] [BaireSpace E]
    {j : E →L[ℂ] H} {k : F →L[ℂ] K} {S : E →ₗ[ℂ] F} (hk : Injective k)
    (h : ∀ x, ‖k (S x)‖ = ‖j x‖) : Continuous S := by
  have hc : Continuous (k.toLinearMap.comp S) := by
    refine continuous_iff_continuousAt.mpr fun x => ?_
    change Tendsto (fun y => k (S y)) (𝓝 x) (𝓝 (k (S x)))
    rw [tendsto_iff_norm_sub_tendsto_zero]
    simpa only [← map_sub, h] using
      (tendsto_iff_norm_sub_tendsto_zero.mp (j.continuous.tendsto x))
  let A : E →L[ℂ] K := ⟨k.toLinearMap.comp S, hc⟩
  obtain ⟨L, hL⟩ := Langlands.Analysis.frechetClosedGraphLift A k hk (fun x => ⟨S x, rfl⟩)
  exact L.continuous.congr fun x => hk (hL x)

end Langlands.Endoscopy.GenericIntertwining.SmoothModel.Wall

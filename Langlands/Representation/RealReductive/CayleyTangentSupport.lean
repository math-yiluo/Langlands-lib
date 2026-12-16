import Langlands.Representation.RealReductive.CompactPartConjugacy
import Langlands.Representation.RealReductive.CayleyWallDensity

/-! # Compact tangents and the support of the adjacent limit sum -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean Langlands.LinearLieGroup MeasureTheory Filter
open scoped Classical ContDiff Manifold Topology
namespace Langlands.RealReductive.RealReductiveGroup
attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance 50] moduleNormedRing moduleNormedAlgebra moduleNormedRing_completeSpace
universe u v w
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] {R : RealReductiveGroup A G} {b h t : LieSubalgebra ℝ R.lieAlgebra}

/-- The compact part of a Cartan is exactly the kernel of the indicated
form on a second Cartan, as subspaces of the ambient Lie algebra. -/
def IsCompactPartKernel (R : RealReductiveGroup A G) (b : LieSubalgebra ℝ R.lieAlgebra)
    {t : LieSubalgebra ℝ R.lieAlgebra} (β : t →ₗ[ℝ] ℂ) : Prop :=
  ∀ X : R.lieAlgebra, X ∈ b ∧ X ∈ R.realKAlgebra ↔ ∃ Y : t, β Y = 0 ∧ (Y : R.lieAlgebra) = X

theorem IsCompactPartKernel.conj_of_weyl {β γ : t →ₗ[ℝ] ℂ}
    (hf : R.IsCompactPartKernel b γ) (hg : R.IsCompactPartKernel h β)
    (hb : R.IsThetaStableCartan b) (hh : R.IsThetaStableCartan h) (ht : R.IsCompactCartan t)
    (j : R.compactWeylGroup t)
    (hj : discreteSeriesWeylRate ht β j = γ ∨ discreteSeriesWeylRate ht β j = -γ) :
    ∃ k : R.maximalCompact, R.conjSubalgebra (k : G) b = h := by
  let k : R.maximalCompact := ⟨(j.out : G)⁻¹, R.maximalCompact.inv_mem
    (R.mem_maximalCompact_of_compactCartan_normalizer ht j.out.property)⟩
  let e := discreteSeriesWeylInverse ht j
  have he (Y : t) : (e Y : R.lieAlgebra) = R.adjoint (k : G) Y :=
    R.coe_cartanConjLieEquiv_symm _ Y
  have hi (Y : t) : β (e Y) = 0 ↔ γ Y = 0 := by
    change discreteSeriesWeylRate ht β j Y = 0 ↔ _
    rcases hj with h|h <;> simp [h]
  have h1 : ∀ X ∈ b, X ∈ R.realKAlgebra → R.adjoint (k : G) X ∈ h := by
    intro X hx hx'
    obtain ⟨Y,hy,rfl⟩ := (hf X).mp ⟨hx,hx'⟩
    exact ((hg _).mpr ⟨e Y,(hi Y).mpr hy,he Y⟩).1
  have h2 : ∀ X ∈ h, X ∈ R.realKAlgebra → ∃ Y ∈ b, R.adjoint (k : G) Y = X := by
    intro X hx hx'
    obtain ⟨Y,hy,rfl⟩ := (hg X).mp ⟨hx,hx'⟩
    obtain ⟨Z,rfl⟩ := e.surjective Y
    exact ⟨Z,((hf _).mpr ⟨Z,(hi Z).mp hy,rfl⟩).1,(he Z).symm⟩
  obtain ⟨u,hu,_⟩ := R.exists_conjSubalgebra_eq_of_compact_parts hb hh k h1 h2
  exact ⟨u,hu⟩

namespace RealCartanRootTriple
variable {α : b →ₗ[ℝ] ℂ} (P : R.RealCartanRootTriple b α)
  (hb : R.IsThetaStableCartan b) (hα : R.IsRealCartanRoot b α)
  (ht : R.IsCompactCartan (P.inverseCayleyCartan hb.1))
local notation "k" => P.inverseCayleyCartan (And.left hb)
local notation "T" => P.inverseCayleyTangent (And.left hb)
local notation "Z" => rankOneRootKernel α
variable {β : (P.inverseCayleyCartan hb.1) →ₗ[ℝ] ℂ}

include ht hα in
theorem isCompactPartKernel_inverseCayleyRoot :
    R.IsCompactPartKernel b (P.inverseCayleyRoot hb.1) := by
  intro X
  constructor
  · rintro ⟨hx,hx'⟩
    let z : Z := ⟨⟨X,hx⟩,cartanRoot_re_eq_zero_of_mem_realKAlgebra hb hα.1 _ hx'⟩
    refine ⟨T z,?_,rfl⟩
    rw [P.inverseCayleyRoot_apply hb.1 _ z.val 0 (by rw [zero_smul, add_zero]; rfl)]
    simp
  · rintro ⟨Y,hy,rfl⟩
    obtain ⟨z,_,r,he⟩ := (P.mem_inverseCayleyCartan hb.1 Y).mp Y.property
    rw [P.inverseCayleyRoot_apply hb.1 Y z r he] at hy
    have hr : r = 0 := by simpa using hy
    exact ⟨by rw [he, hr, zero_smul, add_zero]; exact z.property,ht.2 Y.property⟩

include ht hα in
theorem isCompactPartKernel_of_generator (hr : R.IsRoot k β)
    (hg : R.compactCartanCorootGenerator β = P.inverseCayleyNormal hb.1) :
    R.IsCompactPartKernel b β := by
  rw [P.eq_inverseCayleyRoot_of_generator hb ht hr hg]
  exact P.isCompactPartKernel_inverseCayleyRoot hb hα ht

variable [Fintype (R.compactWeylGroup (P.inverseCayleyCartan hb.1))]
include hα in
theorem wallNormalFiber_eq_empty_of_not_conj (hh : R.IsThetaStableCartan h)
    (hr : R.IsRoot k β) (hf : R.IsCompactPartKernel h β)
    (hnc : ¬ ∃ x : G, R.conjSubalgebra x b = h) : P.wallNormalFiber hb ht β = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro j hj
  have he := P.weylRate_eq_inverseCayleyRoot_or_neg hb ht hr j (Finset.mem_filter.mp hj).2
  obtain ⟨x,hx⟩ := (P.isCompactPartKernel_inverseCayleyRoot hb hα ht).conj_of_weyl hf hb hh ht j he
  exact hnc ⟨x,hx⟩

variable [ConnectedSpace G] [MeasurableSpace G] [BorelSpace G]
  [T2Space G] [SecondCountableTopology G] [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
  {μ : Measure R.zeroGroup} [μ.IsHaarMeasure]
  {δ₁ δ₂ : HilbertRepresentation.{v,w} G} {Θ₁ Θ₂ : G → ℂ}
  {S : Finset ((P.inverseCayleyCartan hb.1) →ₗ[ℝ] ℂ)} {lam : (P.inverseCayleyCartan hb.1) →ₗ[ℝ] ℂ}
local notation "Δ₁" => ((insert β S : Finset _) : Set (k →ₗ[ℝ] ℂ))
local notation "Δ₂" => ((insert (-β) S : Finset _) : Set (k →ₗ[ℝ] ℂ))

include ht hα in
set_option maxHeartbeats 1800000 in
/-- On a different conjugacy class of one-step Cartans the compact Weyl
sum is empty. Thus the sum of adjacent limit characters vanishes along
the positive tubes, regardless of further singularities. -/
theorem adjacentLimitWall_zero_of_not_conj (hh : R.IsThetaStableCartan h)
    (hf : R.IsCompactPartKernel h β) (hnc : ¬ ∃ x : G, R.conjSubalgebra x b = h)
    (hR : R.IsConnectedRealPoints) (hβ : β ∉ S) (hn : -β ∉ S)
    (h₁ : R.IsLimitOfDiscreteSeries k lam Δ₁ δ₁) (h₂ : R.IsLimitOfDiscreteSeries k lam Δ₂ δ₂)
    (hΘ₁ : IsLocalRegularTraceDensity δ₁ 1 μ Θ₁) (hΘ₂ : IsLocalRegularTraceDensity δ₂ 1 μ Θ₂)
    {y : R.cartanSubgroup b} (hy : IsRankOneCartanWall α y) :
    ∀ᶠ z : Z in 𝓝 0, ∀ t : ℝ, 0 < t →
      Θ₁ (rankOneRayPoint y P.coroot (z,t)) + Θ₂ (rankOneRayPoint y P.coroot (z,t)) = 0 := by
  have hr := IsPositiveSystem.isRoot R k h₁.2.2.1 (show β ∈ Δ₁ from Finset.mem_insert_self _ _)
  have hem := P.wallNormalFiber_eq_empty_of_not_conj hb hα ht hh hr hf hnc
  obtain ⟨u,n,hx⟩ := P.exists_wallLogarithm hb hα hy ht
  have he := P.adjacentLimitWall_kernel hb hα hy hR hβ hn h₁ h₂ hΘ₁ hΘ₂ u n hx
  filter_upwards [he, P.eventually_regular_wallCartanPoint hb hα hy ht] with z hz hz'
  intro t ht'
  have hD : (Real.sqrt |R.weylDiscriminant (rankOneRayPoint y P.coroot (z,t))| : ℂ) ≠ 0 :=
    Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (abs_pos.mpr (hz' t ht'))).ne'
  apply (mul_eq_zero.mp _).resolve_left hD
  rw [hz t ht', wallKernelSum, hem, Finset.sum_empty, mul_zero]

end RealCartanRootTriple
end Langlands.RealReductive.RealReductiveGroup

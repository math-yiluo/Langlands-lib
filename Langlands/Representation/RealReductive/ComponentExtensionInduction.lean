import Langlands.Representation.RealReductive.ParabolicCosetResolution

/-! # Finite-index induction of a component parabolic coefficient -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Langlands.Archimedean ContinuousLinearMap Function
open scoped Classical InnerProductSpace
namespace Langlands.RealReductive
universe u v w i
set_option maxHeartbeats 2000000

/-- An isometric model of a unitary representation by finite-index
induction forces the inducing operators to preserve the inner product. -/
theorem HilbertRepresentation.inner_of_inductionEquiv
    {G : Type v} [Group G] [TopologicalSpace G] {δ : HilbertRepresentation.{v,w} G}
    {N : Subgroup G} [N.Normal] [Fintype (G ⧸ N)]
    {E : Type i} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    (hu : δ.IsUnitary) (π : N →* (E →L[ℂ] E))
    (e : δ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : G ⧸ N => E))
    (he : ∀ g x, e (δ.action g x) = finiteIndexInducedAction N π g (e x))
    (n : N) (x y : E) : ⟪π n x,π n y⟫_ℂ = ⟪x,y⟫_ℂ := by
  let J := finiteIndexInducedIdentityInclusion N π
  let a := finiteIndexIdentityRepresentative N
  have h (v : N) : ⟪π (a * v) x,π (a * v) y⟫_ℂ = ⟪J x,J y⟫_ℂ := by
    have h' := hu (v : G) (e.symm (J x)) (e.symm (J y))
    rw [← e.inner_map_map,← e.inner_map_map (e.symm (J x)),he,he,
      e.apply_symm_apply,e.apply_symm_apply] at h'
    unfold J at h' ⊢
    rw [finiteIndexInducedIdentityInclusion_intertwines,
      finiteIndexInducedIdentityInclusion_intertwines] at h'
    refine Eq.trans ?_ h'
    rw [PiLp.inner_apply,Finset.sum_eq_single (1 : G ⧸ N)]
    · rw [finiteIndexInducedIdentityInclusion_apply,finiteIndexInducedIdentityInclusion_apply,
        ite_eq_left rfl,ite_eq_left rfl,map_mul,mul_apply_eq_comp,mul_apply_eq_comp]
    · intro q _ hq
      rw [finiteIndexInducedIdentityInclusion_apply,ite_eq_right hq,inner_zero_left]
    · simp
  simpa only [mul_inv_cancel_left,mul_inv_cancel,map_one,one_apply_eq_self] using
    (h (a⁻¹ * n)).trans (h a⁻¹).symm

namespace ParabolicPair
attribute [local instance] RealReductiveGroup.connectedComponentNormal
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup)
  (ν : P.ComplexDual) (hI : R.IsInnerType) (hu : σ.IsUnitary)
  (τ : HilbertRepresentation.{v,i} P.componentPair.zeroLeviSubgroup)
  {U : Subgroup G} [U.Normal] [Fintype (G ⧸ U)]
local notation "K" => R.maximalCompact
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "p₀" => QuotientGroup.mk' U
local notation "p₁" => MonoidHom.comp (QuotientGroup.mk' U) P.zeroLeviSubgroup.subtype
local notation "m₀" => P.compactLeviToZeroLevi
local notation "M" => P.zeroLeviSubgroup
local notation "N" => MonoidHom.ker p₁

/-- Induce to the full zero Levi from its intersection with `U`. On the
component pair's zero Levi the inducing action is `τ`, and the specified
compact Levi element acts by `b`. -/
def IsComponentExtensionInduction {U : Subgroup G} [U.Normal] (hU : H ≤ U)
    (m : P.compactLevi) (hm : ((m : K) : G) ∈ U) (b : ℂ) : Prop :=
  let V := ((QuotientGroup.mk' U).comp P.zeroLeviSubgroup.subtype).ker
  ∃ (_ : Fintype (M ⧸ V)) (π : V →* (τ.Space →L[ℂ] τ.Space)),
    (∀ x : P.componentPair.zeroLeviSubgroup, π ⟨P.componentZeroLeviInclusion x,
      (QuotientGroup.eq_one_iff _).mpr (hU x.val.property)⟩ = τ.action x) ∧
    (∀ v, π ⟨m₀ m,(QuotientGroup.eq_one_iff _).mpr hm⟩ v = b • v) ∧
    ∃ e : σ.Space ≃ₗᵢ[ℂ] PiLp 2 (fun _ : M ⧸ V => τ.Space),
      ∀ g x, e (σ.action g x) = finiteIndexInducedAction V π g (e x)

omit [Fintype (G ⧸ U)] in
include hI in
/-- Representatives of the ambient quotient can be chosen in the compact Levi. -/
theorem exists_compactLevi_section (hU : H ≤ U) :
    ∃ s : G ⧸ U → P.compactLevi, ∀ a, p₁ (m₀ (s a)) = a := by
  have hs (a : G ⧸ U) : ∃ m : P.compactLevi, p₁ (m₀ m) = a := by
    obtain ⟨m,t,he⟩ := P.exists_compactLevi_mul_component hI a.out
    have hx : p₀ a.out = a := QuotientGroup.out_eq' a
    have ht : p₀ (t : G) = 1 := (QuotientGroup.eq_one_iff _).mpr (hU t.property)
    rw [he,map_mul,ht,mul_one] at hx
    exact ⟨m,hx⟩
  exact Classical.axiomOfChoice hs

include hI hu in
/-- The finite-index coefficient model supplies a coset resolution, using
compact representatives and the first isomorphism theorem. -/
theorem hasComponentCosetModel_of_extension (hU : H ≤ U)
    (m : P.compactLevi) (hm : ((m : K) : G) ∈ U) (b : ℂ)
    (h : P.IsComponentExtensionInduction σ τ hU m hm b) :
    P.HasComponentCosetModel σ τ U m b := by
  obtain ⟨f,π,hπ,hb,e,he⟩ := h
  obtain ⟨s,hs⟩ := P.exists_compactLevi_section hI hU
  have hp : Surjective p₁ := fun a => ⟨m₀ (s a),hs a⟩
  let d := QuotientGroup.quotientKerEquivOfSurjective p₁ hp
  have hd (g : M) : d (QuotientGroup.mk' N g) = p₁ g := rfl
  let t := fun a => m₀ (s a)
  have ht (a : M ⧸ N) : QuotientGroup.mk' N (t (d a)) = a := by
    apply d.injective
    rw [hd]
    exact hs _
  obtain ⟨j,r,hjr,hj,hr⟩ := HilbertRepresentation.exists_cosetResolution_of_inductionEquiv
    π (HilbertRepresentation.inner_of_inductionEquiv hu π e he) e he ht
  refine ⟨s,j,r,HilbertRepresentation.IsCosetResolution.reindex (t := t) d hd hjr,?_,?_,?_⟩
  · intro x y
    rw [← hπ]
    exact (hj _ _).symm
  · intro x y
    rw [← hπ]
    exact hr ⟨P.componentZeroLeviInclusion x,(QuotientGroup.eq_one_iff _).mpr (hU x.val.property)⟩ y
  · intro x
    exact (hj ⟨m₀ m,(QuotientGroup.eq_one_iff _).mpr hm⟩ x).trans
      ((congrArg j (hb x)).trans (map_smul j b x))

include hI hu in
/-- Inducing a coefficient extended across a central compact Levi element
gives the same scalar extension model after normalized induction. -/
theorem scalarExtensionInduction_of_extension (hν : ∀ X, (ν X).re = 0)
    (hU : H ≤ U) (c : U) (m : P.compactLevi) (b : ℂ)
    (hc : (c : G) = ((m : K) : G)) (hz : (c : G) ∈ Subgroup.center G)
    (hg : ∀ g : U, ∃ x : H, g.val = x.val ∨ g.val = x.val * c.val)
    (h : P.IsComponentExtensionInduction σ τ hU m (hc ▸ c.property) b) :
    HilbertRepresentation.IsScalarExtensionInduction hU c b
      (P.componentPair.normalizedInduction τ ν) (P.normalizedInduction σ ν) :=
  P.scalarExtensionInduction_of_componentCosetModel σ ν hI hu τ hν hU c m b hc (hc ▸ hz) hg
    (P.hasComponentCosetModel_of_extension σ hI hu τ hU m _ b h)

end ParabolicPair
end Langlands.RealReductive

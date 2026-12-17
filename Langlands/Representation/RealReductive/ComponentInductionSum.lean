import Langlands.Representation.RealReductive.ComponentDiscreteSeries
import Langlands.Representation.RealReductive.CayleyComponentLimits
import Langlands.Representation.RealReductive.InductionOrthogonalSum

/-! # Inducing the discrete series on the component zero Levi -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open scoped InnerProductSpace
namespace Langlands.RealReductive
universe u v w z i k l t

namespace HilbertRepresentation
variable {G : Type v} [Group G] [TopologicalSpace G]
  {π : HilbertRepresentation.{v,w} G} {ρ : HilbertRepresentation.{v,z} G}
  {ι : Type i} [Fintype ι] {κ : ι → Type k} [∀ a, Fintype (κ a)]
  {τ : ι → HilbertRepresentation.{v,l} G} {δ : (a : ι) → κ a → HilbertRepresentation.{v,t} G}

/-- Combine an equivariant isometric identification, an orthogonal splitting
into possibly reducible blocks and a finite irreducible decomposition of each block. -/
theorem isOrthogonalSumOf_sigma_of_equiv (e : π.Space ≃ₗᵢ[ℂ] ρ.Space)
    (he : ∀ g x, e (π.action g x) = ρ.action g (e x))
    (j : (a : ι) → (τ a).Space →ₗᵢ[ℂ] ρ.Space)
    (hj : ∀ a g x, j a ((τ a).action g x) = ρ.action g (j a x))
    (ho : ∀ a b, a ≠ b → ∀ x y, ⟪j a x, j b y⟫_ℂ = 0)
    (hs : Function.Surjective (fun x : (a : ι) → (τ a).Space => ∑ a, j a (x a)))
    (hd : ∀ a, (τ a).IsOrthogonalSumOf (δ a)) :
    π.IsOrthogonalSumOf (fun p : Sigma κ => δ p.1 p.2) := by
  classical
  choose f hf horth hsurj using hd
  let J (p : Sigma κ) := e.symm.toLinearIsometry.comp ((j p.1).comp (f p.1 p.2))
  refine ⟨J,fun p => ⟨(hf p.1 p.2).1,?_⟩,?_,?_⟩
  · intro g x
    apply e.injective
    change e (e.symm (j p.1 (f p.1 p.2 _))) = e (π.action g (e.symm (j p.1 (f p.1 p.2 x))))
    rw [e.apply_symm_apply, he, e.apply_symm_apply, (hf p.1 p.2).2, hj]
  · rintro ⟨a,b⟩ ⟨c,d⟩ h x y
    refine (e.symm.inner_map_map _ _).trans ?_
    by_cases hac : a = c
    · subst c
      exact ((j a).inner_map_map _ _).trans (horth a b d (fun hbd => h (hbd ▸ rfl)) x y)
    exact ho a c hac _ _
  · intro x
    obtain ⟨y,hy⟩ := hs (e x)
    choose z hz using fun a => hsurj a (y a)
    refine ⟨fun p => z p.1 p.2,?_⟩
    change ∑ p : Sigma κ, e.symm (j p.1 (f p.1 p.2 (z p.1 p.2))) = x
    change ∑ a, j a (y a) = e x at hy
    rw [← map_sum, Fintype.sum_sigma]
    have heq (a : ι) : ∑ b, j a (f a b (z a b)) = j a (y a) := by
      rw [← map_sum]
      exact congrArg (j a) (hz a)
    simp_rw [heq,hy,e.symm_apply_apply]
end HilbertRepresentation

namespace ParabolicPair
variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G]
  [TopologicalSpace G] [IsTopologicalGroup G] {R : RealReductiveGroup A G}
  (P : ParabolicPair R) (σ : HilbertRepresentation.{v,w} P.zeroLeviSubgroup) (ν : P.ComplexDual)
local notation "H" => Subgroup.connectedComponentOfOne G
local notation "Q" => P.componentPair

set_option maxHeartbeats 1200000 in
/-- The restricted induction is the orthogonal sum indexed by pairs consisting
of a coefficient summand and a summand of its induction on the identity component. -/
theorem restrict_normalizedInduction_isOrthogonalSumOf (hI : R.IsInnerType) (hu : σ.IsUnitary)
    {ι : Type i} [Fintype ι] {κ : ι → Type k} [∀ a, Fintype (κ a)]
    {τ : ι → HilbertRepresentation.{v,l} P.componentPair.zeroLeviSubgroup}
    {δ : (a : ι) → κ a → HilbertRepresentation.{v,z} (Subgroup.connectedComponentOfOne G)}
    (hs : (P.componentCoefficient σ).IsOrthogonalSumOf τ)
    (hd : ∀ a, ((Q).normalizedInduction (τ a) ν).IsOrthogonalSumOf (δ a)) :
    ((P.normalizedInduction σ ν).restrict H).IsOrthogonalSumOf (fun p : Sigma κ => δ p.1 p.2) := by
  obtain ⟨j,hj,ho,hsurj⟩ := hs
  obtain ⟨J,hJ,horth,hsum⟩ := (Q).normalizedInduction_orthogonalSum
    (σ := P.componentCoefficient σ) ν τ j (fun a => (hj a).2) ho hsurj
  exact HilbertRepresentation.isOrthogonalSumOf_sigma_of_equiv
    (ρ := (Q).normalizedInduction (P.componentCoefficient σ) ν)
    (τ := fun a => (Q).normalizedInduction (τ a) ν) (δ := δ)
    (P.componentInductionEquiv σ ν hI hu) (P.componentInductionEquiv_intertwines σ ν hI hu)
    J hJ horth hsum hd

private theorem unitary_of_zeroLevi_discreteSeries (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) :
    σ.IsUnitary := by
  obtain ⟨_,_,_,_,_,_,h⟩ := hd
  intro g
  exact h.1 ⟨g,by rw [P.zeroLevi_zeroGroup_eq_top]; trivial⟩

set_option maxHeartbeats 1300000 in
/-- Simultaneous finite decompositions of the coefficient and the induced
representation on the identity component at an imaginary exponent. -/
theorem exists_componentInduction_sums (hI : R.IsInnerType)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0) :
    ∃ (n : ℕ) (τ : Fin n → HilbertRepresentation.{v,w} (Q).zeroLeviSubgroup)
      (m : Fin n → ℕ) (δ : (a : Fin n) → Fin (m a) → HilbertRepresentation.{v,max v w} H),
      (P.componentCoefficient σ).IsOrthogonalSumOf τ ∧
      (∀ a, (Q).zeroLevi.IsIrreducibleDiscreteSeries (τ a) ∧ (τ a).IsUnitary) ∧
      (∀ a, ((Q).normalizedInduction (τ a) ν).IsOrthogonalSumOf (δ a)) ∧
      ((P.normalizedInduction σ ν).restrict H).IsOrthogonalSumOf
        (fun p : (a : Fin n) × Fin (m a) => δ p.1 p.2) := by
  obtain ⟨n,τ,hs,hτ⟩ := P.exists_discreteSeries_componentCoefficient σ hd
  let : ConnectedSpace H := isConnected_iff_connectedSpace.mp isConnected_connectedComponent
  choose m δ hδ using fun a => (Q).exists_isOrthogonalSumOf_normalizedInduction (τ a) ν
    R.identityComponent.isInnerType_of_connectedSpace (hτ a).1.1 (hτ a).2 hν
  exact ⟨n,τ,m,δ,hs,hτ,hδ,P.restrict_normalizedInduction_isOrthogonalSumOf σ ν hI
    (P.unitary_of_zeroLevi_discreteSeries σ hd) hs hδ⟩

/-- It suffices to split the inductions of the individual discrete series
occurring on the component zero Levi into limits with singular reflections
unrealized in the ambient group. -/
def HasComponentLimitSums : Prop :=
  ∀ (τ : HilbertRepresentation.{v,w} (Q).zeroLeviSubgroup),
    (Q).zeroLevi.IsIrreducibleDiscreteSeries τ → τ.IsUnitary →
    ∀ j : τ.Space →ₗᵢ[ℂ] (P.componentCoefficient σ).Space,
      (∀ g x, j (τ.action g x) = (P.componentCoefficient σ).action g (j x)) →
      ∃ (n : ℕ) (δ : Fin n → HilbertRepresentation.{v,w} H),
        ((Q).normalizedInduction τ ν).IsOrthogonalSumOf δ ∧ ∀ a, R.IsFineComponentLimit (δ a)

set_option maxHeartbeats 1000000 in
/-- Recover a fine induction sum from the limit sums for each restricted coefficient. -/
theorem exists_fineInductionSum_of_componentLimitSums (hI : R.IsInnerType)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hf : P.HasComponentLimitSums σ ν) : ∃ n, P.HasFineInductionSum σ ν n := by
  obtain ⟨n,τ,hs,hτ⟩ := P.exists_discreteSeries_componentCoefficient σ hd
  obtain ⟨j,hj,ho,hsurj⟩ := hs
  choose m δ hδ hlim using fun a => hf (τ a) (hτ a).1 (hτ a).2 (j a) (hj a).2
  have hu := P.unitary_of_zeroLevi_discreteSeries σ hd
  have hr := P.restrict_normalizedInduction_isOrthogonalSumOf σ ν hI hu
    (τ := τ) (δ := δ) ⟨j,hj,ho,hsurj⟩ hδ
  exact P.exists_fineInductionSum_of_componentLimits σ ν hI hd.1 hu hν hr (fun p => hlim p.1 p.2)

/-- For full real points the same hypothesis gives the singular coroot witnesses. -/
theorem hasCayleyDecomposition_of_componentLimitSums (hR : R.IsConnectedRealPoints)
    (hd : P.zeroLevi.IsIrreducibleDiscreteSeries σ) (hν : ∀ X, (ν X).re = 0)
    (hf : P.HasComponentLimitSums σ ν) : P.HasCayleyDecomposition σ ν :=
  (P.hasCayleyDecomposition_iff_exists_fineInductionSum σ ν hR).mpr
    (P.exists_fineInductionSum_of_componentLimitSums σ ν (connectedRealPointsInnerType _ _ R hR)
      hd hν hf)

end ParabolicPair
end Langlands.RealReductive

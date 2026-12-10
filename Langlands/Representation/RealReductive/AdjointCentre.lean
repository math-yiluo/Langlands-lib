import Langlands.Representation.RealReductive.IdentityComponentDerivedCenter
import Langlands.Representation.RealReductive.WeylDiscriminantPolynomial
import Langlands.Representation.RealReductive.ZeroGroupIdentityComponentCompactCentreProof

/-! # The kernel of the adjoint representation -/

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- For connected real points, an element commuting with the identity component is central. -/
theorem mem_center_of_commute_connectedComponentOfOne (hR : R.IsConnectedRealPoints)
    {g : G} (hg : ∀ x ∈ Subgroup.connectedComponentOfOne G, Commute g x) :
    g ∈ Subgroup.center G := by
  rw [Subgroup.mem_center_iff]
  intro x
  suffices h : Commute g x from h.eq.symm
  apply R.commute_of_commute_toUnits
  show (R.toUnits g : 𝔸) * R.toUnits x = (R.toUnits x : 𝔸) * R.toUnits g
  apply sub_eq_zero.mp
  apply (Module.forall_dual_apply_eq_zero_iff ℝ _).mp
  intro ℓ
  let p := ℓ.comp (LinearMap.mulLeft ℝ (R.toUnits g : 𝔸) -
    LinearMap.mulRight ℝ (R.toUnits g : 𝔸))
  have hp := R.polynomial_eq_zero_of_eq_zero_on_connectedComponent hR
    (dual_mem_polynomialFunctions p) 1 (fun y hy => by
      have hc := (((hg y hy).map R.toUnits).units_val).eq
      change ℓ ((R.toUnits g : 𝔸) * R.toUnits y - (R.toUnits y : 𝔸) * R.toUnits g) = 0
      rw [hc, sub_self, map_zero])
  exact hp x

/-- The kernel of the adjoint representation of the connected real points is the centre. -/
theorem adjoint_eq_one_iff_mem_center_of_connectedRealPoints (hR : R.IsConnectedRealPoints)
    (g : G) : R.adjoint g = 1 ↔ g ∈ Subgroup.center G := by
  refine ⟨?_, fun hg => LinearEquiv.ext (R.adjoint_eq_self_of_mem_center hg)⟩
  intro hg
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  apply R.mem_center_of_commute_connectedComponentOfOne hR
  have hle : Subgroup.closure (Set.range R.exp) ≤ Subgroup.centralizer {g} := by
    rw [Subgroup.closure_le]
    rintro _ ⟨X, rfl⟩
    rw [SetLike.mem_coe, Subgroup.mem_centralizer_singleton_iff]
    have hX : R.adjoint g X = X := by
      rw [hg]
      rfl
    have hc := ((R.adjoint_eq_self_iff_commute g X).mp hX).exp_right
    rw [← R.coe_toUnits_exp] at hc
    exact (R.commute_of_commute_toUnits hc).eq.symm
  intro x hx
  have hc := hle (R.connectedComponentOfOne_le_closure_range_exp hx)
  rw [Subgroup.mem_centralizer_singleton_iff] at hc
  exact hc.symm

/-- The adjoint representation descended to the quotient by the centre. -/
noncomputable def adjointQuotient :
    G ⧸ Subgroup.center G →* (R.lieAlgebra ≃ₗ[ℝ] R.lieAlgebra) :=
  QuotientGroup.lift (Subgroup.center G) R.adjoint
    (fun _ hg => LinearEquiv.ext (R.adjoint_eq_self_of_mem_center hg))

@[simp] theorem adjointQuotient_mk (g : G) :
    R.adjointQuotient (g : G ⧸ Subgroup.center G) = R.adjoint g := rfl

/-- The adjoint representation is faithful modulo the centre for connected real points. -/
theorem adjointQuotient_injective (hR : R.IsConnectedRealPoints) :
    Function.Injective R.adjointQuotient := by
  apply (QuotientGroup.injective_lift_iff (Subgroup.center G) R.adjoint _).mpr
  exact SetLike.ext fun g => (R.adjoint_eq_one_iff_mem_center_of_connectedRealPoints hR g).symm

end Langlands.RealReductive.RealReductiveGroup

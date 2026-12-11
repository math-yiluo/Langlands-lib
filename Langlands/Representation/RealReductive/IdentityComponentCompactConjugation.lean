import Langlands.Representation.RealReductive.CartanIdentityComponentTransport
import Langlands.Representation.RealReductive.CompactCartanIdentityComponentProof
import Langlands.Representation.RealReductive.EllipticCartanInducedLimit
import Langlands.Representation.RealReductive.SmoothVectorsLie

/-! # Conjugation of the identity component by compact representatives -/

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

attribute [local instance 100] LieRing.ofAssociativeRing
attribute [local instance] connectedComponentNormal

universe u v w

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (R : RealReductiveGroup A G)

local notation "H" => Subgroup.connectedComponentOfOne G
local notation "S" => R.identityComponent

/-- Every component conjugate of a Hilbert action is equivalent to one
obtained by conjugation by a maximal compact representative. -/
theorem exists_equivalent_conjNormal_of_maximalCompact
    (τ : HilbertRepresentation.{v, w} H) (g : G) :
    ∃ k : R.maximalCompact, (τ.conjNormal (k : G)).IsEquivalent (τ.conjNormal g) := by
  obtain ⟨k, hk⟩ := (compactCartanIdentityComponent R).2.1 (g : G ⧸ H)
  let b : H := ⟨g * (k : G)⁻¹, by
    simpa only [div_eq_mul_inv] using (QuotientGroup.eq_iff_div_mem.mp hk.symm)⟩
  have hg : (b : G) * (k : G) = g := by
    change (g * (k : G)⁻¹) * (k : G) = g
    group
  have hInv (x : H) (v : τ.Space) : τ.action x⁻¹ (τ.action x v) = v := by
    change (τ.action x⁻¹ * τ.action x) v = v
    rw [← map_mul, inv_mul_cancel, map_one]
    rfl
  let e := ContinuousLinearEquiv.equivOfInverse (τ.action b) (τ.action b⁻¹) (hInv b)
    (fun v => by simpa only [inv_inv] using hInv b⁻¹ v)
  refine ⟨k, e, fun x y => ?_⟩
  change τ.action b (τ.action (MulAut.conjNormal (k : G) x) y) =
    τ.action (MulAut.conjNormal g x) (τ.action b y)
  change (τ.action b * τ.action (MulAut.conjNormal (k : G) x)) y =
    (τ.action (MulAut.conjNormal g x) * τ.action b) y
  rw [← map_mul, ← map_mul]
  congr 2
  apply Subtype.ext
  simp only [Subgroup.coe_mul, MulAut.conjNormal_apply, ← hg]
  group

/-- The adjoint action of an ambient element on the identity component's Lie algebra. -/
def identityComponentAdjoint (a : G) : (S).lieAlgebra ≃ₗ⁅ℝ⁆ (S).lieAlgebra :=
  R.lieEquivToIdentityComponent.symm.trans
    ((R.adjointLie a).trans R.lieEquivToIdentityComponent)

/-- Exponentiation intertwines the adjoint action and conjugation on the
identity component. -/
theorem exp_identityComponentAdjoint (a : G) (X : (S).lieAlgebra) :
    (S).exp (R.identityComponentAdjoint a X) = MulAut.conjNormal a ((S).exp X) := by
  let E := R.lieEquivToIdentityComponent
  apply Subtype.ext
  change ((S).exp (E (R.adjoint a (E.symm X))) : G) = _
  rw [R.coe_exp_lieEquivToIdentityComponent, R.exp_adjoint_apply, MulAut.conjNormal_apply,
    ← R.coe_exp_lieEquivToIdentityComponent (E.symm X), LieEquiv.apply_symm_apply]

theorem conjNormal_mem_identityComponent_maximalCompact_iff
    (k : R.maximalCompact) (x : H) :
    MulAut.conjNormal (k : G) x ∈ (S).maximalCompact ↔ x ∈ (S).maximalCompact := by
  rw [(compactCartanIdentityComponent R).2.2.2.2]
  change (MulAut.conjNormal (k : G) x : G) ∈ R.maximalCompact ↔ (x : G) ∈ R.maximalCompact
  rw [MulAut.conjNormal_apply]
  constructor
  · intro hx
    have h := R.maximalCompact.mul_mem
      (R.maximalCompact.mul_mem (R.maximalCompact.inv_mem k.property) hx) k.property
    convert h using 1
    group
  · exact fun hx => R.maximalCompact.mul_mem
      (R.maximalCompact.mul_mem k.property hx) (R.maximalCompact.inv_mem k.property)

/-- A compact element of the ambient group acts on the maximal compact
subgroup of its identity component by conjugation. -/
def identityComponentCompactConj (k : R.maximalCompact) :
    MulAut (S).maximalCompact where
  toFun x := ⟨MulAut.conjNormal (k : G) (x : H),
    (R.conjNormal_mem_identityComponent_maximalCompact_iff k x).mpr x.2⟩
  invFun x := ⟨(MulAut.conjNormal (k : G)).symm x, by
    apply (R.conjNormal_mem_identityComponent_maximalCompact_iff k _).mp
    rw [MulEquiv.apply_symm_apply]
    exact x.2⟩
  left_inv x := Subtype.ext ((MulAut.conjNormal (k : G)).symm_apply_apply (x : H))
  right_inv x := Subtype.ext ((MulAut.conjNormal (k : G)).apply_symm_apply (x : H))
  map_mul' x y := Subtype.ext (map_mul (MulAut.conjNormal (k : G)) (x : H) (y : H))

end Langlands.RealReductive.RealReductiveGroup

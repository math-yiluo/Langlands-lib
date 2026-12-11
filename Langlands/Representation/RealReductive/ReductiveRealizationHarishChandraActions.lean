import Langlands.Algebra.LieEnvelopingEquiv
import Langlands.Representation.RealReductive.ReductiveRealizationHarishChandraSpace
import Langlands.Representation.RealReductive.InnerType

/-! # Harish-Chandra actions under equivalences of linear realizations -/

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w z

variable {G : Type v} [Group G] [TopologicalSpace G]
  {H : Type w} [Group H] [TopologicalSpace H]

private theorem continuous_toMonoidHom (e : G ≃ₜ* H) :
    Continuous (e.toMonoidHom : G → H) := e.continuous

/-- Pull back a Hilbert action along a topological group equivalence. -/
abbrev HilbertRepresentation.comapEquiv (π : HilbertRepresentation.{w, z} H) (e : G ≃ₜ* H) :
    HilbertRepresentation.{v, z} G :=
  π.comap e.toMonoidHom (continuous_toMonoidHom e)

namespace RealReductiveGroup

variable [IsTopologicalGroup G] [IsTopologicalGroup H]
  {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  (R : RealReductiveGroup 𝔸 G) (S : RealReductiveGroup 𝔸 H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)

local notation "l" => R.lieAlgEquivOfToUnitsEquiv e S he

/-- The identification of the real Lie algebras extended to complex scalars. -/
def complexLieAlgEquivOfToUnitsEquiv : R.complexLieAlgebra ≃ₗ⁅ℂ⁆ S.complexLieAlgebra :=
  Langlands.Algebra.LieEnvelopingEquiv.complex l

local notation "j" => R.complexLieAlgEquivOfToUnitsEquiv S e he

@[simp] theorem complexLieAlgEquivOfToUnitsEquiv_tmul (c : ℂ) (X : R.lieAlgebra) :
    j (c ⊗ₜ[ℝ] X) = c ⊗ₜ[ℝ] l X :=
  rfl

theorem complexLieAlgEquivOfToUnitsEquiv_adjoint (g : G) (Y : R.complexLieAlgebra) :
    j (R.complexAdjoint g Y) = S.complexAdjoint (e g) (j Y) := by
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
      simp only [complexAdjoint_tmul, complexLieAlgEquivOfToUnitsEquiv_tmul,
        R.lieAlgEquivOfToUnitsEquiv_adjoint e S he]
  | add X Y hX hY => simp only [map_add, hX, hY]

variable (π : HilbertRepresentation.{w, z} H) (hD : R.dagger = S.dagger)

local notation "πₑ" => π.comapEquiv e
local notation "V" => harishChandraSpace R (HilbertRepresentation.toFrechet πₑ)
local notation "W" => harishChandraSpace S π.toFrechet
local notation "kEq" => R.maximalCompactEquivOfToUnitsEquiv e S he hD

/-- The equality of smooth compact-finite subspaces as an equivalence of their carriers. -/
def harishChandraSpaceEquivOfToUnitsEquiv : V ≃ₗ[ℂ] W :=
  LinearEquiv.ofEq _ _ (R.harishChandraSpace_comap S e he π hD)

local notation "E" => R.harishChandraSpaceEquivOfToUnitsEquiv S e he π hD

@[simp] theorem coe_harishChandraSpaceEquivOfToUnitsEquiv (x : V) :
    (E x).val = x.val :=
  rfl

variable {ρR : Representation ℂ R.maximalCompact
      (harishChandraSpace R (π.comapEquiv e).toFrechet)}
  {dR : R.complexLieAlgebra →ₗ⁅ℂ⁆
      Module.End ℂ (harishChandraSpace R (π.comapEquiv e).toFrechet)}
  {ρS : Representation ℂ S.maximalCompact (harishChandraSpace S π.toFrechet)}
  {dS : S.complexLieAlgebra →ₗ⁅ℂ⁆ Module.End ℂ (harishChandraSpace S π.toFrechet)}
  (hR : IsHarishChandraModuleOf R (π.comapEquiv e).toFrechet ρR dR)
  (hS : IsHarishChandraModuleOf S π.toFrechet ρS dS)

include hR hS

/-- The equivalence of Harish-Chandra spaces intertwines the compact actions. -/
theorem harishChandraSpaceEquivOfToUnitsEquiv_compact (k : R.maximalCompact) (x : V) :
    E (ρR k x) = ρS (kEq k) (E x) := by
  apply Subtype.ext
  exact (hR.1 k x).trans (hS.1 (kEq k) (E x)).symm

/-- The equivalence of Harish-Chandra spaces intertwines the differentiated actions. -/
theorem harishChandraSpaceEquivOfToUnitsEquiv_lie (Y : R.complexLieAlgebra) (x : V) :
    E (dR Y x) = dS (j Y) (E x) := by
  have hreal (X : R.lieAlgebra) :
      E (dR ((1 : ℂ) ⊗ₜ[ℝ] X) x) = dS ((1 : ℂ) ⊗ₜ[ℝ] l X) (E x) := by
    apply Subtype.ext
    exact (hR.2.1 X x).trans
      ((R.lieDerivativeFrechet_comap S e he π X x.val).trans (hS.2.1 (l X) (E x)).symm)
  induction Y using TensorProduct.inductionOn with
  | tmul c X =>
      have hc : c ⊗ₜ[ℝ] X = c • ((1 : ℂ) ⊗ₜ[ℝ] X) := by
        rw [TensorProduct.smul_tmul', smul_eq_mul, mul_one]
      rw [hc]
      simp only [map_smul, LinearMap.smul_apply, complexLieAlgEquivOfToUnitsEquiv_tmul, hreal]
  | add X Y hX hY => simp only [map_add, LinearMap.add_apply, hX, hY]

end RealReductiveGroup

end Langlands.RealReductive

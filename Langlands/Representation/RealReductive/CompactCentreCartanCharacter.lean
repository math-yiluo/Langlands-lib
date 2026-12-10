import Langlands.Representation.RealReductive.CompactCentreCharacterDifferential
import Langlands.Representation.RealReductive.CompactCentreDerivedCartanProduct

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

local notation "𝔷" => LieAlgebra.center ℝ R.lieAlgebra
local notation "B" => P.derivedGroup.compactCartanSubgroup C.cartan

/-- Projection from the full compact Cartan Lie algebra to the central summand. -/
def centralProjection : 𝔱 →ₗ[ℝ] 𝔷 :=
  (𝔱.toSubmodule.subtype.comp (LinearMap.id - C.inclusion.comp C.projection)).codRestrict
    (𝔷).toSubmodule C.sub_inclusion_projection_mem_center

/-- The form on the full Cartan with the specified derived and central parts. -/
def extendCartanForm (ν : C.cartan →ₗ[ℝ] ℂ) (η : 𝔷 →ₗ[ℝ] ℂ) : 𝔱 →ₗ[ℝ] ℂ :=
  ν.comp C.projection + η.comp C.centralProjection

@[simp]
theorem extendCartanForm_comp_inclusion (ν : C.cartan →ₗ[ℝ] ℂ) (η : 𝔷 →ₗ[ℝ] ℂ) :
    (C.extendCartanForm ν η).comp C.inclusion = ν := by
  ext Y
  have hCentre : C.centralProjection (C.inclusion Y) = 0 := by
    apply Subtype.ext
    change ((C.inclusion Y - C.inclusion (C.projection (C.inclusion Y)) : 𝔱) :
      R.lieAlgebra) = 0
    simp [C.projection_leftInverse Y]
  simp [extendCartanForm, C.projection_leftInverse Y, hCentre]

/-- Characters on the two compact Cartan factors which agree on the overlap give a
continuous character of the full compact Cartan. -/
theorem exists_cartanCharacter_of_agreement (ξ : B →* ℂˣ)
    (χ : centreIdentityComponent G →* ℂˣ) (hξ : Continuous ξ) (hχ : Continuous χ)
    (hAgree : ∀ (d : B) (z : centreIdentityComponent G),
      ((d : commutator G) : G) = (z : G) → ξ d = χ z) :
    ∃ ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ, Continuous ψ ∧
      ∀ (d : B) (z : centreIdentityComponent G),
        ψ (C.cartanCentreMultiplication (d, z)) = ξ d * χ z := by
  let ψProd := ξ.noncommCoprod χ (fun d z => Commute.all (ξ d) (χ z))
  have hKer : C.cartanCentreMultiplication.ker ≤ ψProd.ker := by
    intro x hx
    have h := hAgree x.1 x.2⁻¹ (C.eq_inv_of_mem_ker_cartanCentreMultiplication x hx)
    rw [MonoidHom.mem_ker, MonoidHom.noncommCoprod_apply, h, map_inv, inv_mul_cancel]
  let hQ := C.isQuotientMap_cartanCentreMultiplication
  let ψ := C.cartanCentreMultiplication.liftOfSurjective hQ.surjective ⟨ψProd, hKer⟩
  have hψ (x : B × centreIdentityComponent G) :
      ψ (C.cartanCentreMultiplication x) = ξ x.1 * χ x.2 :=
    C.cartanCentreMultiplication.liftOfRightInverse_comp_apply
      (Function.surjInv hQ.surjective) (Function.rightInverse_surjInv hQ.surjective)
      ⟨ψProd, hKer⟩ x
  have hProd : Continuous (fun x : B × centreIdentityComponent G => ξ x.1 * χ x.2) :=
    (hξ.comp continuous_fst).mul (hχ.comp continuous_snd)
  refine ⟨ψ, hQ.continuous_iff.mpr ?_, fun d z => hψ (d, z)⟩
  simpa only [Function.comp_def, hψ] using hProd

private def derivedCartanExp (Y : C.cartan) : B :=
  ⟨P.derivedGroup.exp (Y : P.derivedGroup.lieAlgebra),
    P.derivedGroup.exp_mem_connectedComponentOfOne _, fun X hX => by
    let := moduleNormedRing 𝔸
    let := moduleNormedAlgebra 𝔸
    apply (P.derivedGroup.adjoint_eq_self_iff_commute _ _).mpr
    rw [P.derivedGroup.coe_toUnits_exp]
    exact (P.derivedGroup.commute_of_mem_thetaStableCartan
      C.cartan_compact.isThetaStableCartan Y.property hX).exp_left⟩

private theorem cartanCentreMultiplication_exp (X : 𝔱) :
    (C.cartanCentreMultiplication
      (C.derivedCartanExp (C.projection X), P.centreExp (C.centralProjection X)) : G) =
        R.exp (X : R.lieAlgebra) := by
  change (P.derivedGroup.exp (C.projection X : P.derivedGroup.lieAlgebra) : G) *
    R.exp (C.centralProjection X : R.lieAlgebra) = _
  rw [P.exp_inclusion, ← C.inclusion_apply]
  rw [← R.exp_add_of_commute
    (R.commute_of_mem_center (C.centralProjection X).property _).symm]
  congr 1
  change (C.inclusion (C.projection X) : R.lieAlgebra) +
    ((X - C.inclusion (C.projection X) : 𝔱) : R.lieAlgebra) = X
  rw [Submodule.coe_sub, add_sub_cancel]

/-- The differential of a descended product character is the extension of its two
factor differentials. -/
theorem isCharacterDifferential_of_cartanCentreProduct
    {ψ : R.compactCartanSubgroup 𝔱 →* ℂˣ} {ξ : B →* ℂˣ}
    {χ : centreIdentityComponent G →* ℂˣ} {ν : C.cartan →ₗ[ℝ] ℂ} {η : 𝔷 →ₗ[ℝ] ℂ}
    (hψ : ∀ (d : B) (z : centreIdentityComponent G),
      ψ (C.cartanCentreMultiplication (d, z)) = ξ d * χ z)
    (hξ : P.derivedGroup.IsCharacterDifferential C.cartan ξ ν)
    (hχ : P.IsCentreCharacterDifferential χ η) :
    R.IsCharacterDifferential 𝔱 ψ (C.extendCartanForm ν η) := by
  intro X b hb
  rw [show b = C.cartanCentreMultiplication
      (C.derivedCartanExp (C.projection X), P.centreExp (C.centralProjection X)) from
    Subtype.ext (hb.trans (C.cartanCentreMultiplication_exp X).symm), hψ, Units.val_mul,
    hξ (C.projection X) (C.derivedCartanExp (C.projection X)) rfl, hχ (C.centralProjection X)]
  exact (Complex.exp_add _ _).symm

end Langlands.RealReductive.CompactCentreDerivedProduct.CartanData

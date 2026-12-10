import Langlands.Representation.RealReductive.CompactCentreDerivedParameters
import Mathlib.Topology.LocalAtTarget

noncomputable section

open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.CompactCentreDerivedProduct

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup 𝔸 G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}

private theorem adjoint_centreIdentityComponent (P : CompactCentreDerivedProduct R)
    (z : centreIdentityComponent G)
    (Y : R.lieAlgebra) : R.adjoint (z : G) Y = Y := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  obtain ⟨X, hX, hExp⟩ := P.exp_center_surjective z
  have hLie := (LieModule.mem_maxTrivSubmodule ℝ R.lieAlgebra R.lieAlgebra X).mp hX Y
  have hCommute : Commute (X : 𝔸) (Y : 𝔸) := by
    have h := congrArg (fun Z : R.lieAlgebra => (Z : 𝔸)) hLie
    change (Y : 𝔸) * (X : 𝔸) - (X : 𝔸) * (Y : 𝔸) = 0 at h
    exact (sub_eq_zero.mp h).symm
  apply (R.adjoint_eq_self_iff_commute _ _).mpr
  rw [← hExp, R.coe_toUnits_exp]
  exact hCommute.exp_left

/-- Inclusion of the connected central torus in the compact Cartan subgroup. -/
def centreCartanInclusion (P : CompactCentreDerivedProduct R)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) : centreIdentityComponent G →* R.compactCartanSubgroup 𝔱 :=
  (centreIdentityComponent G).subtype.codRestrict _ fun z => by
    obtain ⟨X, _, hExp⟩ := P.exp_center_surjective z
    refine ⟨?_, fun Y _ => P.adjoint_centreIdentityComponent z Y⟩
    change (z : G) ∈ Subgroup.connectedComponentOfOne G
    rw [← hExp]
    exact R.exp_mem_connectedComponentOfOne X

namespace CartanData

variable {P : CompactCentreDerivedProduct R} (C : P.CartanData 𝔱)

private theorem adjoint_lieInclusion (C : P.CartanData 𝔱) (d : commutator G)
    (X : P.derivedGroup.lieAlgebra) :
    R.adjoint (d : G) (P.lieInclusion X) = P.lieInclusion (P.derivedGroup.adjoint d X) := by
  have h := C.adjoint_inclusion d ((1 : ℂ) ⊗ₜ[ℝ] X)
  simp only [complexInclusion_tmul, RealReductiveGroup.complexAdjoint_tmul] at h
  let re : R.complexLieAlgebra →ₗ[ℝ] R.lieAlgebra :=
    (TensorProduct.lid ℝ R.lieAlgebra).toLinearMap.comp
      (TensorProduct.map Complex.reCLM.toLinearMap LinearMap.id)
  have hre (Y : R.lieAlgebra) : re ((1 : ℂ) ⊗ₜ[ℝ] Y) = Y := by
    simp [re]
  simpa only [hre] using congrArg re h

/-- The preimage of the compact Cartan under multiplication consists of the derived compact
Cartan times the connected central torus. -/
theorem mul_mem_compactCartanSubgroup_iff (d : commutator G) (z : centreIdentityComponent G) :
    derivedCentreMultiplication G (d, z) ∈ R.compactCartanSubgroup 𝔱 ↔
      d ∈ P.derivedGroup.compactCartanSubgroup C.cartan := by
  constructor
  · intro h
    let := P.derived_connected
    refine ⟨?_, fun X hX => ?_⟩
    · change d ∈ connectedComponent (1 : commutator G)
      rw [PreconnectedSpace.connectedComponent_eq_univ]
      exact Set.mem_univ _
    · have hFixed := h.2 _ (C.inclusion ⟨X, hX⟩).property
      rw [derivedCentreMultiplication_apply, map_mul, LinearEquiv.mul_apply,
        P.adjoint_centreIdentityComponent, C.inclusion_apply, C.adjoint_lieInclusion]
        at hFixed
      exact P.projection_inclusion.injective hFixed
  · intro hd
    have h := (R.compactCartanSubgroup 𝔱).mul_mem
      (C.cartanGroupInclusion ⟨d, hd⟩).property (P.centreCartanInclusion 𝔱 z).property
    change ((C.cartanGroupInclusion ⟨d, hd⟩ : G) * (z : G)) ∈
      R.compactCartanSubgroup 𝔱 at h
    rwa [C.cartanGroupInclusion_apply] at h

/-- Multiplication restricted to the derived compact Cartan and the central torus. -/
def cartanCentreMultiplication :
    P.derivedGroup.compactCartanSubgroup C.cartan × centreIdentityComponent G →*
      R.compactCartanSubgroup 𝔱 :=
  ((derivedCentreMultiplication G).comp
    ((P.derivedGroup.compactCartanSubgroup C.cartan).subtype.prodMap
      (MonoidHom.id (centreIdentityComponent G)))).codRestrict _ fun x =>
    (C.mul_mem_compactCartanSubgroup_iff _ _).mpr x.1.property

@[simp]
theorem cartanCentreMultiplication_apply
    (d : P.derivedGroup.compactCartanSubgroup C.cartan) (z : centreIdentityComponent G) :
    (C.cartanCentreMultiplication (d, z) : G) = ((d : commutator G) : G) * (z : G) :=
  rfl

/-- The compact Cartan multiplication map gives the quotient topology on the full Cartan. -/
theorem isQuotientMap_cartanCentreMultiplication :
    Topology.IsQuotientMap C.cartanCentreMultiplication := by
  let B : Set G := R.compactCartanSubgroup 𝔱
  let D : Set (commutator G) := P.derivedGroup.compactCartanSubgroup C.cartan
  have hPreimage : D ×ˢ (Set.univ : Set (centreIdentityComponent G)) =
      (derivedCentreMultiplication G) ⁻¹' B := by
    ext ⟨d, z⟩
    simpa [B, D] using (C.mul_mem_compactCartanSubgroup_iff d z).symm
  let e : D × centreIdentityComponent G ≃ₜ ((derivedCentreMultiplication G) ⁻¹' B) :=
    ((Homeomorph.refl D).prodCongr (Homeomorph.Set.univ (centreIdentityComponent G)).symm).trans
      ((Homeomorph.Set.prod D Set.univ).symm.trans (Homeomorph.setCongr hPreimage))
  have hOpen : IsOpenMap C.cartanCentreMultiplication :=
    (P.finiteCentralCover.isLocalHomeomorph.isOpenMap.restrictPreimage B).comp e.isOpenMap
  have hContinuous : Continuous C.cartanCentreMultiplication := by
    apply continuous_induced_rng.2
    exact (continuous_subtype_val.comp (continuous_subtype_val.comp continuous_fst)).mul
      (continuous_subtype_val.comp continuous_snd)
  apply hOpen.isQuotientMap hContinuous
  intro b
  obtain ⟨⟨d, z⟩, h⟩ := P.finiteCentralCover.surjective (b : G)
  have hd : d ∈ D := (C.mul_mem_compactCartanSubgroup_iff d z).mp (h.symm ▸ b.property)
  exact ⟨(⟨d, hd⟩, z), Subtype.ext h⟩

/-- The two factors of a kernel element are inverse in the ambient group. -/
theorem eq_inv_of_mem_ker_cartanCentreMultiplication
    (x : P.derivedGroup.compactCartanSubgroup C.cartan × centreIdentityComponent G)
    (hx : x ∈ C.cartanCentreMultiplication.ker) :
    ((x.1 : commutator G) : G) = (x.2 : G)⁻¹ := by
  exact eq_inv_of_mul_eq_one_left (congrArg Subtype.val (MonoidHom.mem_ker.mp hx))

end CartanData

end Langlands.RealReductive.CompactCentreDerivedProduct

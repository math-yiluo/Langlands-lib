import Langlands.Representation.RealReductive.Bridge.SimilitudeTestFunctions
import Langlands.Representation.RealReductive.Regular

/-! # Equivalences preserving the linear realization of a real reductive group -/

noncomputable section

open Langlands.LinearLieGroup
open scoped ContDiff Manifold

set_option autoImplicit false

namespace Langlands.RealReductive.RealReductiveGroup

universe u v w

attribute [local instance 100] LieRing.ofAssociativeRing

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸] [TopologicalSpace 𝔸]
  [IsModuleTopology ℝ 𝔸] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {H : Type w} [Group H] [TopologicalSpace H] [IsTopologicalGroup H]
  (R : RealReductiveGroup 𝔸 G) (S : RealReductiveGroup 𝔸 H)
  (e : G ≃ₜ* H) (he : ∀ g, S.toUnits (e g) = R.toUnits g)

include he

private theorem toSubmodule_lieAlgebra_eq_of_toUnitsEquiv :
    R.lieAlgebra.toSubmodule = S.lieAlgebra.toSubmodule := by
  let := moduleNormedRing 𝔸
  ext X
  change X ∈ R.lieAlgebra ↔ X ∈ S.lieAlgebra
  rw [R.mem_lieAlgebra, S.mem_lieAlgebra]
  constructor
  · intro h t
    obtain ⟨g, hg⟩ := h t
    exact ⟨e g, by rwa [he]⟩
  · intro h t
    obtain ⟨g, hg⟩ := h t
    exact ⟨e.symm g, by rwa [← he, e.apply_symm_apply]⟩

/-- Realizations with the same image identify their Lie algebras as subspaces of the ambient
algebra. -/
def lieEquivOfToUnitsEquiv : R.lieAlgebra ≃ₗ[ℝ] S.lieAlgebra :=
  LinearEquiv.ofEq _ _ (R.toSubmodule_lieAlgebra_eq_of_toUnitsEquiv S e he)

@[simp] theorem coe_lieEquivOfToUnitsEquiv (X : R.lieAlgebra) :
    (R.lieEquivOfToUnitsEquiv S e he X : 𝔸) = X := rfl

@[simp] theorem coe_lieEquivOfToUnitsEquiv_symm (X : S.lieAlgebra) :
    ((R.lieEquivOfToUnitsEquiv S e he).symm X : 𝔸) = X := rfl

private theorem weylDiscriminantCoefficients_toUnitsEquiv (g : G) (j : ℕ) :
    S.weylDiscriminantCoefficients (e g) j = R.weylDiscriminantCoefficients g j := by
  let L := R.lieEquivOfToUnitsEquiv S e he
  have hAdj : (S.adjoint (e g)).toLinearMap = L.conj (R.adjoint g).toLinearMap := by
    apply LinearMap.ext
    intro X
    apply Subtype.ext
    rw [LinearEquiv.conj_apply_apply]
    simp only [L, LinearEquiv.coe_coe, coe_lieEquivOfToUnitsEquiv, coe_adjoint_apply,
      coe_lieEquivOfToUnitsEquiv_symm, he]
  rw [weylDiscriminantCoefficients, weylDiscriminantCoefficients, hAdj, LinearEquiv.charpoly_conj]

/-- The Weyl discriminant is preserved by a topological group equivalence that identifies the
realizations in the same ambient algebra. -/
theorem weylDiscriminant_toUnitsEquiv (g : G) :
    S.weylDiscriminant (e g) = R.weylDiscriminant g := by
  classical
  unfold weylDiscriminant
  rw [R.weylDiscriminantCoefficients_toUnitsEquiv S e he]
  congr 1
  apply Nat.find_congr'
  intro j
  constructor
  · rintro ⟨a, ha, hne⟩
    have hmem : e.symm a ∈ connectedComponent (1 : G) := by
      have h := e.symm.continuous.mapsTo_connectedComponent (1 : H) ha
      change e.symm a ∈ connectedComponent (e.symm 1) at h
      rwa [map_one] at h
    exact ⟨e.symm a, hmem, by
      rwa [← R.weylDiscriminantCoefficients_toUnitsEquiv S e he, e.apply_symm_apply]⟩
  · rintro ⟨a, ha, hne⟩
    have hmem : e a ∈ connectedComponent (1 : H) := by
      have h := e.continuous.mapsTo_connectedComponent (1 : G) ha
      change e a ∈ connectedComponent (e 1) at h
      rwa [map_one] at h
    exact ⟨e a, hmem, by rwa [R.weylDiscriminantCoefficients_toUnitsEquiv S e he]⟩

/-- A topological group equivalence preserving the realization is smooth in the exponential
charts. -/
theorem contMDiff_toUnitsEquiv :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := S.expChartedSpace
    ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, S.lieAlgebra) ∞ e := by
  let := moduleNormedRing 𝔸
  let := moduleNormedAlgebra 𝔸
  let := moduleNormedRing_completeSpace 𝔸
  let := R.expChartedSpace
  let := S.expChartedSpace
  let := S.rangeChartedSpace
  have h : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, 𝔸) ∞
      (fun x => ((S.toUnits (e x) : 𝔸ˣ) : 𝔸)) := by
    simpa only [he] using Bridge.contMDiff_coe_toUnits R
  have hr : ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, S.lieAlgebra) ∞
      (S.rangeEquiv ∘ e) := fun x => S.isExpLieAlgebra.contMDiffAt_of_val (h x)
  have hh : S.rangeEquiv.symm ∘ (S.rangeEquiv ∘ e) = e :=
    funext fun x => S.rangeEquiv.symm_apply_apply (e x)
  rw [← hh]
  exact (S.contMDiff_rangeEquiv_and_symm ∞).2.comp hr

end Langlands.RealReductive.RealReductiveGroup

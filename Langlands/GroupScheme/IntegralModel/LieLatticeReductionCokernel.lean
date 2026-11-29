import Langlands.GroupScheme.IntegralModel.LieLatticeReduction
import Mathlib.LinearAlgebra.Isomorphisms

/-! # The Lie-lattice quotient of a model morphism and the special-fibre cokernel

Let `R` be a local domain with fraction field `K`, maximal ideal `𝔪` and residue field `𝔣`, and
let `f : N.Hom M (𝟙 G)` be a morphism of integral models of `G` extending the identity of the
generic group. Then `N.lieLattice ≤ M.lieLattice` inside `Lie(G)`. If `N` and `M` are smooth
and `𝔪 • M.lieLattice ≤ N.lieLattice`, Lie reduction of `M` identifies the quotient
`M.lieLattice / N.lieLattice` with the cokernel of the differential
`Lie(N_𝔣) → Lie(M_𝔣)` of the special-fibre map of `f`. -/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry
open scoped Pointwise

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1000000
set_option synthInstance.maxHeartbeats 160000

namespace Langlands.GroupScheme.IntegralModel

variable {R K : Type u} [CommRing R] [IsDomain R] [IsLocalRing R]
  [Field K] [Algebra R K] [IsFractionRing R K]
  {G : GroupScheme (Spec (CommRingCat.of K))} [IsAffineHom G.X.hom]
  {M N : IntegralModel R K G}

local notation "𝔪" => IsLocalRing.maximalIdeal R

/-- For a smooth source model `N`, Lie reduction of `M` maps the preimage of `N.lieLattice` in
the Lie module of `M` onto the image of the differential of the special-fibre map of `f`. -/
theorem Hom.map_lieReduction_comap_lieLattice (f : N.Hom M (𝟙 G)) (hN : N.IsSmooth) :
    (N.lieLattice.comap M.lieMap).map M.lieReduction =
      LinearMap.range (GenericLie.map R f.specialFibreMap) := by
  ext X
  change (∃ V : M.LieModule, M.lieMap V ∈ N.lieLattice ∧ M.lieReduction V = X) ↔
    ∃ Y : GenericLie R N.specialFibre, GenericLie.map R f.specialFibreMap Y = X
  constructor
  · rintro ⟨V, hV, rfl⟩
    obtain ⟨U, hU⟩ := (N.mem_lieLattice (M.lieMap V)).mp hV
    have hn := f.lieMap_naturality U
    rw [GenericLie.map_id, hU] at hn
    have he : Lie.targetMapLinear f.hom (CommRingCat.of R) U = V := M.lieMap_injective hn
    refine ⟨N.lieReduction U, ?_⟩
    rw [← f.lieReduction_naturality, he]
  · rintro ⟨Y, rfl⟩
    obtain ⟨U, rfl⟩ := N.lieReduction_surjective hN Y
    refine ⟨Lie.targetMapLinear f.hom (CommRingCat.of R) U, ?_, f.lieReduction_naturality U⟩
    rw [f.lieMap_naturality, GenericLie.map_id]
    exact ⟨U, rfl⟩

/-- For a smooth model `M` with `𝔪 • M.lieLattice ≤ N.lieLattice`, the kernel of Lie reduction
of `M` lies in the preimage of `N.lieLattice` in the Lie module of `M`. -/
theorem ker_lieReduction_le_comap_lieLattice
    (hM : M.IsSmooth) (h : 𝔪 • M.lieLattice ≤ N.lieLattice) :
    LinearMap.ker M.lieReduction ≤ N.lieLattice.comap M.lieMap := by
  rw [M.ker_lieReduction hM, Submodule.smul_le]
  intro a ha X _
  change M.lieMap (a • X) ∈ N.lieLattice
  rw [map_smul]
  exact h (Submodule.smul_mem_smul ha ⟨X, rfl⟩)

/-- When `N → M` extends the generic identity, both models are smooth and the Lie lattice of
`N` contains `𝔪 • M.lieLattice`, Lie reduction of `M` identifies the quotient of the Lie
lattice of `M` by that of `N` with the cokernel of the differential of the special-fibre
map. -/
def lieLatticeQuotientEquivSpecialFibreCokernel (f : N.Hom M (𝟙 G))
    (hN : N.IsSmooth) (hM : M.IsSmooth) (h : 𝔪 • M.lieLattice ≤ N.lieLattice) :
    (M.lieLattice ⧸ N.lieLattice.comap M.lieLattice.subtype) ≃ₗ[R]
      (GenericLie R M.specialFibre ⧸ LinearMap.range (GenericLie.map R f.specialFibreMap)) := by
  let red := (Submodule.mkQ (LinearMap.range (GenericLie.map R f.specialFibreMap))).comp
    M.lieReduction
  have hker : LinearMap.ker red = N.lieLattice.comap M.lieMap := by
    rw [LinearMap.ker_comp, Submodule.ker_mkQ, ← f.map_lieReduction_comap_lieLattice hN]
    exact Submodule.comap_map_eq_self (ker_lieReduction_le_comap_lieLattice hM h)
  have hL : Submodule.map M.lieLatticeEquiv.toLinearMap (N.lieLattice.comap M.lieMap) =
      N.lieLattice.comap M.lieLattice.subtype := by
    ext X
    constructor
    · rintro ⟨Y, hY, rfl⟩
      exact hY
    · intro hX
      let Y := M.lieLatticeEquiv.symm X
      have hY : M.lieLatticeEquiv Y = X := M.lieLatticeEquiv.apply_symm_apply X
      refine ⟨Y, ?_, hY⟩
      change (M.lieLatticeEquiv Y).val ∈ N.lieLattice
      rw [hY]
      exact hX
  exact (Submodule.Quotient.equiv _ _ M.lieLatticeEquiv hL).symm.trans
    ((Submodule.quotEquivOfEq _ _ hker.symm).trans
      (red.quotKerEquivOfSurjective ((Submodule.mkQ_surjective _).comp
        (M.lieReduction_surjective hM))))

/-- On the class of the lattice element `M.lieMap X`, the comparison is the class of the
residue reduction `M.lieReduction X` in the cokernel. -/
theorem lieLatticeQuotientEquivSpecialFibreCokernel_mk (f : N.Hom M (𝟙 G))
    (hN : N.IsSmooth) (hM : M.IsSmooth) (h : 𝔪 • M.lieLattice ≤ N.lieLattice)
    (X : M.LieModule) :
    lieLatticeQuotientEquivSpecialFibreCokernel f hN hM h
      (Submodule.Quotient.mk (M.lieLatticeEquiv X)) =
      Submodule.Quotient.mk (M.lieReduction X) := by
  simp only [lieLatticeQuotientEquivSpecialFibreCokernel, LinearEquiv.trans_apply,
    Submodule.Quotient.equiv_symm, Submodule.Quotient.equiv_apply, Submodule.mapQ_apply,
    Submodule.quotEquivOfEq_mk,
    LinearMap.quotKerEquivOfSurjective_apply_mk, LinearMap.comp_apply]
  change Submodule.Quotient.mk (M.lieReduction (M.lieLatticeEquiv.symm (M.lieLatticeEquiv X))) = _
  rw [M.lieLatticeEquiv.symm_apply_apply]

end Langlands.GroupScheme.IntegralModel

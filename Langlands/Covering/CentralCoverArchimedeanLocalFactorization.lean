import Langlands.Covering.CentralCoverAutomorphicForms

/-! # Local archimedean factorization at finite level -/

noncomputable section

universe u v

open AlgebraicGeometry CategoryTheory Filter Set
open scoped CategoryTheory.MonObj Topology

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace Langlands.Covering.CentralCover

open Langlands.GroupScheme Langlands.Global Langlands.Global.AdelicGroupPoints
open Langlands.Automorphic.GroupSchemeFunctions (InfinitePlotSmoothFunctions)

section Factorization

variable {F : Type u} [Field F] [NumberField F]
  {G : GroupScheme (Spec (CommRingCat.of F))} [IsAffine G.X.left]
  {E : Type v} [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
  {π : E →* AdelicGroupPoints F G} {φ : E → ℂ} {e : E}
  {h : InfiniteAdelicGroupPoints F G → ℂ}

/-- At finite level an archimedean slice gives the germ on the entire covering
through the infinite projection. -/
theorem IsArchimedeanSlice.eventually_apply_infinite (hs : IsArchimedeanSlice π φ e h)
    (hπ : IsFiniteCentralCovering π) {L : Subgroup E}
    (hL : IsFiniteLevelSubgroup π L) (hFixed : IsRightInvariantUnder L φ) :
    ∀ᶠ y in 𝓝 (1 : E), φ (e * y) = h (infinite F G (π y)) := by
  obtain ⟨W, hW, hWL⟩ := hL.2
  have hmul : Continuous (fun x : E × E => x.1⁻¹ * x.2) :=
    continuous_fst.inv.mul continuous_snd
  have ht : Tendsto (fun x : E × E => x.1⁻¹ * x.2) (𝓝 ((1 : E), (1 : E))) (𝓝 (1 : E)) :=
    hmul.tendsto' _ _ (by simp)
  have hW' := ht hW
  rw [nhds_prod_eq] at hW'
  obtain ⟨U, hU, V, hV, hUV⟩ := Filter.mem_prod_iff.mp hW'
  let D := {y : E | ∀ x : InfiniteAdelicGroupPoints F G, π y = ofInfinite F G x → φ (e * y) = h x}
  have hD : D ∈ 𝓝 (1 : E) := hs
  have himage : π '' (U ∩ D) ∈ 𝓝 (1 : AdelicGroupPoints F G) := by
    simpa only [map_one] using hπ.isCoveringMap.isOpenMap.image_mem_nhds (inter_mem hU hD)
  have hInf : Tendsto (fun y : E => ofInfinite F G (infinite F G (π y))) (𝓝 (1 : E))
      (𝓝 (1 : AdelicGroupPoints F G)) :=
    ((ofInfinite F G).continuous.comp ((infinite F G).continuous.comp hπ.isCoveringMap.continuous)).tendsto'
      _ _ (show ofInfinite F G (infinite F G (π 1)) = 1 by simp only [map_one])
  filter_upwards [hV, hInf himage] with y hy hyInf
  obtain ⟨z, ⟨hzU, hzD⟩, hz⟩ := hyInf
  have hzW : z⁻¹ * y ∈ W := hUV (show (z, y) ∈ U ×ˢ V from ⟨hzU, hy⟩)
  have hfin : infinite F G (π (z⁻¹ * y)) = 1 := by
    simp only [map_mul, map_inv, hz, infinite_ofInfinite, inv_mul_cancel]
  have hzL := hWL _ hzW hfin
  calc
    φ (e * y) = φ ((e * z) * (z⁻¹ * y)) := congrArg φ (by group)
    _ = φ (e * z) := hFixed _ hzL _
    _ = h (infinite F G (π y)) := hzD _ hz

omit [IsTopologicalGroup E] in
/-- An archimedean germ written through the infinite projection restricts to
an archimedean slice. -/
theorem IsArchimedeanSlice.of_eventually_apply_infinite
    (he : ∀ᶠ y in 𝓝 (1 : E), φ (e * y) = h (infinite F G (π y))) :
    IsArchimedeanSlice π φ e h := by
  filter_upwards [he] with y hy x hx
  rw [hy, hx, infinite_ofInfinite]

end Factorization

/-- A smooth function at finite level on a finite central covering is locally
given by a smooth function of the infinite adelic projection. -/
def CoverArchimedeanLocalFactorizationStatement : Prop :=
  ∀ (F : Type u) [Field F] [NumberField F]
    (G : GroupScheme (Spec (CommRingCat.of F))) [IsAffine G.X.left]
    (E : Type v) [Group E] [TopologicalSpace E] [IsTopologicalGroup E]
    (π : E →* AdelicGroupPoints F G) (φ : E → ℂ),
    IsFiniteCentralCovering π → IsSmoothFunction π φ →
    ∀ e : E, ∃ h : InfinitePlotSmoothFunctions F G,
      ∀ᶠ y in 𝓝 (1 : E), φ (e * y) = h.val (infinite F G (π y))

theorem coverArchimedeanLocalFactorization : CoverArchimedeanLocalFactorizationStatement.{u, v} := by
  intro F _ _ G _ E _ _ _ π φ hπ hφ e
  obtain ⟨L, hL, hFixed⟩ := hφ.2.2
  obtain ⟨h, hs⟩ := hφ.2.1 e
  exact ⟨h, hs.eventually_apply_infinite hπ hL hFixed⟩

end Langlands.Covering.CentralCover

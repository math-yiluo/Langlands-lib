import Langlands.Stabilization.Conventions.AuxiliaryDataStatement
import Langlands.AlgebraicGeometry.PointTopology.RepresentedSubgroup
import Langlands.AlgebraicGeometry.PointTopology.RationalPointGroups
import Langlands.GroupScheme.InnerAutomorphismHom

/-! # Proof: Arthur's auxiliary data and test functions in the Library's framework

This module proves `ArthurAuxiliaryStatement`: the trivial twist is geometrically inner, and over
a nonarchimedean local field the test functions compactly supported modulo the central torus
(`moduloCenterTestSpace`) are the Library's `Auxiliary.testSpace`. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory AlgebraicGeometry
open scoped CategoryTheory.MonObj

namespace Langlands.Stabilization.Conventions

open Langlands.GroupScheme Langlands.Endoscopy.SimultaneousTransfer
open Langlands.AlgebraicGeometry.PointTopology
open scoped PointInstances

universe u

/-- A compact subset of the target of an open surjection from a weakly locally compact space is
covered by the image of a compact set. -/
theorem exists_isCompact_image_superset {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
    [WeaklyLocallyCompactSpace X] {π : X → Y} (ho : IsOpenMap π) (hs : Function.Surjective π)
    {K : Set Y} (hK : IsCompact K) : ∃ L : Set X, IsCompact L ∧ K ⊆ π '' L := by
  choose N hNc hN using fun x : X => exists_compact_mem_nhds x
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x => π '' interior (N x))
    (fun x => ho _ isOpen_interior) (fun y _ => by
      obtain ⟨x, rfl⟩ := hs y
      exact Set.mem_iUnion.2 ⟨x, x, mem_interior_iff_mem_nhds.2 (hN x), rfl⟩)
  refine ⟨⋃ x ∈ t, N x, t.isCompact_biUnion (fun x _ => hNc x), ?_⟩
  intro y hy
  obtain ⟨x, hx, hyx⟩ := Set.mem_iUnion₂.1 (ht hy)
  obtain ⟨z, hz, rfl⟩ := hyx
  exact ⟨z, Set.mem_biUnion hx (interior_subset hz), rfl⟩

/-- Arthur's auxiliary group with trivial twist is geometrically inner. -/
theorem geometricallyInner_refl {F : Type u} [Field F] (J : GroupScheme (Spec (CommRingCat.of F))) :
    GeometricallyInner (Iso.refl J) := by
  refine ⟨1, ?_⟩
  ext1
  rw [Functor.mapIso_refl, Iso.refl_hom, innerIso_one_hom]

theorem moduloCenter_eq_testSpace : ∀ {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F]
    [IsNonarchimedeanLocalField F] {H J : GroupScheme (Spec (CommRingCat.of F))}
    [IsAffine H.X.left] [IsAffine J.X.left] [LocallyOfFiniteType J.X.hom] {θ : H ≅ H}
    {φ : J ≅ J} (E : Auxiliary θ φ), E.Action → ∀ χ : rationalPoints E.C.toGrp →* ℂˣ,
      moduloCenterTestSpace E χ = E.testSpace χ := by
  intro F _ _ _ _ H J _ _ _ θ φ E A χ
  let : LocallyCompactSpace (rationalPoints J) := rationalPoint_locallyCompactSpace F J
  have cont : Continuous E.project := continuous_rationalPointMap F E.π.hom.hom
  have hc : ∀ c, E.project (E.includeCenter c) = 1 := fun c => by
    change E.includeCenter c ∈ E.project.ker
    rw [A.kernel]
    exact ⟨c, rfl⟩
  ext f
  constructor
  · rintro ⟨hf, cf, K, hK, sf⟩
    refine ⟨hf, cf, E.project '' K, hK.image cont, fun p hp => ?_⟩
    obtain ⟨c, hcK⟩ := sf p hp
    exact ⟨_, hcK, by rw [map_mul, hc, one_mul]⟩
  · rintro ⟨hf, cf, K, hK, sf⟩
    obtain ⟨L, hL, hKL⟩ := exists_isCompact_image_superset A.openMap A.surjective hK
    refine ⟨hf, cf, L, hL, fun p hp => ?_⟩
    obtain ⟨q, hq, hqp⟩ := hKL (sf p hp)
    have ker : q * p⁻¹ ∈ E.project.ker := by
      rw [MonoidHom.mem_ker, map_mul, hqp, map_inv, mul_inv_cancel]
    rw [A.kernel] at ker
    obtain ⟨c, hc'⟩ := ker
    refine ⟨c, ?_⟩
    rw [hc', inv_mul_cancel_right]
    exact hq

theorem arthurAuxiliary : ArthurAuxiliaryStatement.{u} :=
  ⟨fun J => geometricallyInner_refl J, moduloCenter_eq_testSpace⟩

end Langlands.Stabilization.Conventions

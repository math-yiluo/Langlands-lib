import Langlands.AlgebraicGeometry.LocallyNoetherianComponentSchemes
import Langlands.AlgebraicGeometry.SmoothConnectedRelativeDimensionProof

/-! # Connected affine charts of constant relative dimension -/

noncomputable section

open CategoryTheory AlgebraicGeometry Topology

set_option autoImplicit false

namespace Langlands.AlgebraicGeometry

/-- A clopen subset of an affine scheme is an affine open: it is the basic
open set of an idempotent global section. -/
theorem isAffineOpen_of_isClopen {X : Scheme.{0}} [IsAffine X] (U : X.Opens)
    (hU : IsClopen (U : Set X)) : IsAffineOpen U := by
  let s : Set (PrimeSpectrum Γ(X, ⊤)) := X.isoSpec.inv.base ⁻¹' (U : Set X)
  have hs : IsClopen s := hU.preimage X.isoSpec.inv.base.hom.continuous
  obtain ⟨e, -, he⟩ := PrimeSpectrum.exists_idempotent_basicOpen_eq_of_isClopen hs
  have key (x : X) : x ∈ U ↔ X.isoSpec.hom.base x ∈ s := by
    change x ∈ U ↔ X.isoSpec.inv.base (X.isoSpec.hom.base x) ∈ U
    rw [← Scheme.Hom.comp_apply, Iso.hom_inv_id]
    rfl
  have hUe : U = X.basicOpen e := by
    rw [← Scheme.map_PrimeSpectrum_basicOpen_of_affine]
    ext x
    exact (key x).trans (by rw [he]; exact Iff.rfl)
  rw [hUe]
  exact (isAffineOpen_top X).basicOpen e

/-- Every point of a locally Noetherian scheme smooth over a base has a
connected affine open neighborhood on which the morphism is smooth of some
constant relative dimension. -/
theorem exists_connected_affine_chart {Y Z : Scheme.{0}} (f : Y ⟶ Z) [Smooth f]
    [IsLocallyNoetherian Y] (y : Y) :
    ∃ (U : Y.Opens) (d : ℕ), y ∈ U ∧ IsAffineOpen U ∧ ConnectedSpace U ∧
      SmoothOfRelativeDimension d (U.ι ≫ f) := by
  obtain ⟨V, hV, hyV, -⟩ := exists_isAffineOpen_mem_and_subset (show y ∈ (⊤ : Y.Opens) from trivial)
  have : IsAffine V := hV
  let y' : V := ⟨y, hyV⟩
  let W : V.toScheme.Opens := componentOpen V.toScheme (ConnectedComponents.mk y')
  have hWset : (W : Set V) = connectedComponent y' := componentOpen_mk V.toScheme y'
  have hWc : IsClopen (W : Set V) := ⟨by rw [hWset]; exact isClosed_connectedComponent, W.isOpen⟩
  have hWa : IsAffineOpen W := isAffineOpen_of_isClopen W hWc
  let U : Y.Opens := V.ι ''ᵁ W
  have hUset : (U : Set Y) = V.ι.base '' (W : Set V.toScheme) := rfl
  have hconn : ConnectedSpace U := by
    apply isConnected_iff_connectedSpace.mp
    rw [hUset, hWset]
    exact isConnected_connectedComponent.image _ V.ι.base.hom.continuous.continuousOn
  obtain ⟨d, hd⟩ := smoothConnectedRelativeDimension U.toScheme Z (U.ι ≫ f) inferInstance hconn
  refine ⟨U, d, ?_, hWa.image_of_isOpenImmersion V.ι, hconn, hd⟩
  rw [← SetLike.mem_coe, hUset]
  refine ⟨y', ?_, rfl⟩
  change y' ∈ (W : Set V.toScheme)
  rw [hWset]
  exact mem_connectedComponent

end Langlands.AlgebraicGeometry

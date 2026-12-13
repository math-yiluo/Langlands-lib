import Langlands.Representation.RealReductive.DerivedCompactRoots
import Langlands.Representation.RealReductive.DerivedCompactWeyl

noncomputable section

set_option autoImplicit false

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup 𝔸 G)

/-- The compact Cartan comparison for the multiplication of the derived group
and the connected centre. -/
def RealReductiveGroup.derivedCentreCartanData [ConnectedSpace G]
    (hc : IsCompact (Subgroup.center G : Set G)) {t : LieSubalgebra ℝ R.lieAlgebra}
    (h : R.IsCompactCartan t) : (R.derivedCentreProduct hc).CartanData t where
  cartan := R.derivedCompactCartan t
  cartan_compact := R.isCompactCartan_derivedCompactCartan h
  inclusion := R.derivedCompactInclusion t
  projection := R.derivedCompactProjection h
  inclusion_apply := fun _ => rfl
  projection_apply := fun _ => rfl
  cartanGroupInclusion := R.derivedCartanGroupInclusion h
  cartanGroupInclusion_apply := fun _ => rfl
  root_iff := R.derivedCompact_root_iff h
  roots_image := R.derivedCompact_roots_image h
  compact_root_iff := R.derivedCompact_compactRoot_iff h
  root_space_image := R.derivedCompact_rootSpace h
  root_pairing := fun lam α _ => R.derivedCompact_rootPairing h lam α
  adjoint_inclusion := R.complexAdjoint_derivedComplexInclusion
  normalizerInclusion := R.derivedNormalizerInclusion h
  normalizerInclusion_apply := fun _ => rfl
  weylEquiv := R.derivedWeylEquiv h
  weylEquiv_mk := R.derivedWeylEquiv_mk h
  normalizer_preserves_cartan := R.derivedNormalizer_preserves_cartan h
  weylAct_restrict := R.derivedCompact_weylAct h
  weyl_det := R.derivedCompact_weyl_det h

/-- A connected linear real reductive group with compact centre is the finite central
product of its derived group and the connected centre, with compatible Cartan data. -/
theorem compactCentreDerivedProduct : CompactCentreDerivedProductStatement R := by
  intro hG hc
  exact ⟨R.derivedCentreProduct hc, fun _ h => ⟨R.derivedCentreCartanData hc h⟩⟩

end Langlands.RealReductive

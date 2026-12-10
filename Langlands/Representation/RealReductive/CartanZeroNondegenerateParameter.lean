import Langlands.Representation.RealReductive.CartanZeroRoots
import Langlands.Representation.RealReductive.EllipticCartanCompactRootStabilizer
import Langlands.Representation.RealReductive.LimitOfDiscreteSeries

/-!
# Nondegeneracy on the zero Cartan

Compact roots extend from the zero Cartan by the central projection.
The absence of a negative Weyl stabilizer implies that the restriction of the
differential has nonzero pairing with every compact root there.
-/

noncomputable section

open scoped TensorProduct

namespace Langlands.RealReductive.RealReductiveGroup

universe u v

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A]
  [TopologicalSpace A] [IsModuleTopology ℝ A]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  (R : RealReductiveGroup A G) {h : LieSubalgebra ℝ R.lieAlgebra} (hI : R.IsInnerType)

local notation "S" => R.zeroReductive hI
local notation "h₀" => R.zeroCartanSubalgebra hI h

private theorem complexZeroLieInclusion_mem_kAlgebra {X : (S).complexLieAlgebra}
    (hX : X ∈ (S).kAlgebra) : R.complexZeroLieInclusion hI X ∈ R.kAlgebra := by
  have hLe : (S).kAlgebra.toSubmodule ≤
      R.kAlgebra.toSubmodule.comap (R.complexZeroLieInclusion hI) := by
    rw [(S).kAlgebra_toSubmodule_eq_span, Submodule.span_le]
    rintro _ ⟨Z, hZ, rfl⟩
    change R.complexZeroLieInclusion hI ((1 : ℂ) ⊗ₜ[ℝ] Z) ∈ R.kAlgebra.toSubmodule
    rw [R.complexZeroLieInclusion_tmul, R.kAlgebra_toSubmodule_eq_span]
    exact Submodule.subset_span ⟨R.zeroLieInclusion hI Z, hZ, rfl⟩
  exact hLe hX

/-- Extend a compact root of the zero Cartan to a compact root of the original Cartan. -/
def zeroCartanCompactRootExtension (hh : R.IsThetaStableCartan h)
    (β : {ν : h₀ →ₗ[ℝ] ℂ // (S).IsCompactRoot h₀ ν}) :
    {ν : h →ₗ[ℝ] ℂ // R.IsCompactRoot h ν} := by
  let α := β.val.comp (R.zeroCartanProjection hI hh.1)
  have hα : R.IsCartanRoot h α :=
    (R.isCartanRoot_comp_zeroCartanProjection_iff hI hh.1 β.val).mpr β.property.1
  refine ⟨α, hα, ?_⟩
  obtain ⟨X, hX, hXne⟩ := ((S).cartanRootSpace h₀ β.val).ne_bot_iff.mp β.property.1.2
  let Z := R.complexZeroLieInclusion hI X
  have hZ : Z ∈ R.cartanRootSpace h α :=
    (R.complexZeroLieInclusion_mem_cartanRootSpace_iff hI hh.1 β.val X).mpr hX
  have hZne : Z ≠ 0 := fun he =>
    hXne (R.complexZeroLieInclusion_injective hI (he.trans (map_zero _).symm))
  have hSpan := eq_span_singleton_of_mem_of_finrank_eq_one
    (R.finrank_cartanRootSpace_eq_one hh hα) hZ hZne
  change R.cartanRootSpace h α ≤ R.kAlgebra.toSubmodule
  rw [hSpan, Submodule.span_le, Set.singleton_subset_iff]
  exact R.complexZeroLieInclusion_mem_kAlgebra hI (β.property.2 hX)

/-- The extended compact root is the original form composed with projection. -/
theorem zeroCartanCompactRootExtension_apply (hh : R.IsThetaStableCartan h)
    (β : {ν : h₀ →ₗ[ℝ] ℂ // (S).IsCompactRoot h₀ ν}) (Z : h) :
    (R.zeroCartanCompactRootExtension hI hh β).val Z =
      β.val (R.zeroCartanProjection hI hh.1 Z) :=
  rfl

/-- A genuine character without a negative Weyl stabilizer gives a nondegenerate
parameter on the zero Cartan for any positive system. -/
theorem isNondegenerateParameter_zeroCartan_of_no_negative_stabilizer
    (hR : R.IsConnectedRealPoints) (hh : R.IsEllipticCartan h)
    {P : Finset (h →ₗ[ℝ] ℂ)} (hP : R.IsCartanPositiveSystem h P)
    {η : R.rhoCover h P →* ℂˣ} (hη : R.IsGenuineRhoCoverCharacter h P η)
    (hNo : ¬ R.HasNegativeRhoCoverWeylStabilizer h P η)
    {lam : h →ₗ[ℝ] ℂ} (hLam : R.IsRhoCoverDifferential h P η lam)
    (Δ : Set (h₀ →ₗ[ℝ] ℂ)) :
    (S).IsNondegenerateParameter h₀ (R.zeroCartanRootRestriction hI h lam) Δ := by
  intro β _ hβ
  have hα := (R.zeroCartanCompactRootExtension hI hh.1 ⟨β, hβ⟩).property
  change R.IsCompactRoot h (β.comp (R.zeroCartanProjection hI hh.1.1)) at hα
  rw [← R.zeroCartanRootRestriction_comp_projection hI hh.1.1 β,
    R.rootPairing_zeroCartanRootRestriction hI hh.1.1 lam hα.1]
  intro hSingular
  exact hNo (exists_negative_rhoCoverWeylStabilizer_of_compactRoot hR hI hh hP hη hLam hα hSingular)

end Langlands.RealReductive.RealReductiveGroup

import Langlands.Representation.RealReductive.DiscreteSeriesParameter
import Langlands.Representation.RealReductive.FiniteCover
import Mathlib.Algebra.Lie.Semisimple.Defs
import Mathlib.GroupTheory.NoncommCoprod

noncomputable section

set_option autoImplicit false

open MeasureTheory
open scoped ContDiff Manifold TensorProduct

namespace Langlands.RealReductive

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v

variable {𝔸 : Type u} [Ring 𝔸] [Algebra ℝ 𝔸] [FiniteDimensional ℝ 𝔸]
  [TopologicalSpace 𝔸] [IsModuleTopology ℝ 𝔸]
  {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- The identity component of the centre, viewed as a subgroup of the whole group. -/
def centreIdentityComponent (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : Subgroup G :=
  (Subgroup.connectedComponentOfOne (Subgroup.center G)).map (Subgroup.center G).subtype

theorem centreIdentityComponent_le_center : centreIdentityComponent G ≤ Subgroup.center G :=
  fun _ ⟨z, _, hz⟩ => hz ▸ z.property

/-- Multiplication of the derived subgroup and the identity component of the centre. -/
def derivedCentreMultiplication (G : Type v) [Group G] [TopologicalSpace G]
    [IsTopologicalGroup G] : commutator G × centreIdentityComponent G →* G :=
  (commutator G).subtype.noncommCoprod (centreIdentityComponent G).subtype
    (fun d z => Subgroup.mem_center_iff.mp (centreIdentityComponent_le_center z.property) d)

@[simp]
theorem derivedCentreMultiplication_apply (d : commutator G) (z : centreIdentityComponent G) :
    derivedCentreMultiplication G (d, z) = (d : G) * (z : G) :=
  rfl

/-- The finite central product and its compatibility with compact subgroups, exponential
coordinates and Haar integration. The groups on the two factors use their subgroup topologies. -/
structure CompactCentreDerivedProduct (R : RealReductiveGroup 𝔸 G) where
  /-- The linear structure on the derived group. -/
  derivedGroup : RealReductiveGroup 𝔸 (commutator G)
  /-- The linear structure on the central torus. -/
  centralTorus : RealReductiveGroup 𝔸 (centreIdentityComponent G)
  derived_toUnits : derivedGroup.toUnits = R.toUnits.comp (commutator G).subtype
  central_toUnits : centralTorus.toUnits = R.toUnits.comp (centreIdentityComponent G).subtype
  derived_connected : ConnectedSpace (commutator G)
  derived_semisimple : LieAlgebra.HasTrivialRadical ℝ derivedGroup.lieAlgebra
  derived_finite_center : (Subgroup.center (commutator G) : Set (commutator G)).Finite
  torus_compact : CompactSpace (centreIdentityComponent G)
  finiteCentralCover : IsFiniteCentralCover (derivedCentreMultiplication G)
  target_zeroGroup : R.zeroGroup = ⊤
  derived_zeroGroup : derivedGroup.zeroGroup = ⊤
  target_lieSplitComponent : R.lieSplitComponent = ⊥
  derived_lieSplitComponent : derivedGroup.lieSplitComponent = ⊥
  /-- The image of the product of the maximal compact and the central torus is the
  maximal compact of the target. -/
  maximalCompact_image :
    (derivedCentreMultiplication G) ''
        ((derivedGroup.maximalCompact : Set (commutator G)) ×ˢ Set.univ) =
      (R.maximalCompact : Set G)
  lieInclusion : derivedGroup.lieAlgebra →ₗ⁅ℝ⁆ R.lieAlgebra
  lieProjection : R.lieAlgebra →ₗ⁅ℝ⁆ derivedGroup.lieAlgebra
  projection_inclusion : Function.LeftInverse lieProjection lieInclusion
  central_remainder : ∀ X : R.lieAlgebra,
    X - lieInclusion (lieProjection X) ∈ LieAlgebra.center ℝ R.lieAlgebra
  central_fixed : ∀ (g : G) (X : R.lieAlgebra),
    X ∈ LieAlgebra.center ℝ R.lieAlgebra → R.adjoint g X = X
  exp_inclusion : ∀ X : derivedGroup.lieAlgebra,
    (derivedGroup.exp X : G) = R.exp (lieInclusion X)
  exp_center_mem : ∀ X ∈ LieAlgebra.center ℝ R.lieAlgebra,
    R.exp X ∈ centreIdentityComponent G
  exp_center_surjective : ∀ z : centreIdentityComponent G,
    ∃ X ∈ LieAlgebra.center ℝ R.lieAlgebra, R.exp X = (z : G)
  pSpace_equiv : derivedGroup.pSpace ≃ₗ[ℝ] R.pSpace
  /-- Central multiplication preserves regularity relative to the derived group's
  discriminant. -/
  regular_iff : ∀ d : commutator G, ∀ z : centreIdentityComponent G,
    R.IsRegular (derivedCentreMultiplication G (d, z)) ↔ derivedGroup.IsRegular d
  /-- Smooth functions descend through the local diffeomorphism. -/
  smooth_descent :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := R.expChartedSpace
    letI := derivedGroup.expChartedSpace
    letI := centralTorus.expChartedSpace
    ∀ f : G → ℂ,
      ContMDiff (𝓘(ℝ, derivedGroup.lieAlgebra).prod 𝓘(ℝ, centralTorus.lieAlgebra))
        𝓘(ℝ, ℂ) ∞ (f ∘ derivedCentreMultiplication G) →
      ContMDiff 𝓘(ℝ, R.lieAlgebra) 𝓘(ℝ, ℂ) ∞ f
  /-- A continuous torus character is smooth in exponential coordinates. -/
  smooth_torus_character :
    letI := moduleNormedRing 𝔸
    letI := moduleNormedAlgebra 𝔸
    letI := centralTorus.expChartedSpace
    ∀ χ : centreIdentityComponent G →* ℂˣ, Continuous χ →
      ContMDiff 𝓘(ℝ, centralTorus.lieAlgebra) 𝓘(ℝ, ℂ) ∞
        (fun z => ((χ z : ℂˣ) : ℂ))
  /-- Haar measure on the slice is the pushforward of product Haar measure, with the
  central factor assigned total mass one. -/
  haar_product :
    ∀ [MeasurableSpace R.zeroGroup] [BorelSpace R.zeroGroup]
      [MeasurableSpace derivedGroup.zeroGroup] [BorelSpace derivedGroup.zeroGroup]
      [MeasurableSpace (centreIdentityComponent G)] [BorelSpace (centreIdentityComponent G)]
      (μ : Measure R.zeroGroup), μ.IsHaarMeasure →
      ∃ (ν : Measure derivedGroup.zeroGroup) (τ : Measure (centreIdentityComponent G)),
        ν.IsHaarMeasure ∧ τ.IsHaarMeasure ∧ IsProbabilityMeasure τ ∧
        (ν.prod τ).map
          (fun x : derivedGroup.zeroGroup × centreIdentityComponent G =>
            (⟨derivedCentreMultiplication G (x.1, x.2),
              target_zeroGroup.symm ▸ Subgroup.mem_top _⟩ : R.zeroGroup)) = μ

namespace CompactCentreDerivedProduct

variable {R : RealReductiveGroup 𝔸 G}

/-- The complexification of the inclusion of the derived Lie algebra. -/
def complexInclusion (P : CompactCentreDerivedProduct R) :
    P.derivedGroup.complexLieAlgebra →ₗ⁅ℂ⁆ R.complexLieAlgebra where
  __ := P.lieInclusion.toLinearMap.baseChange ℂ
  map_lie' {x y} := by
    change P.lieInclusion.toLinearMap.baseChange ℂ ⁅x, y⁆ =
      ⁅P.lieInclusion.toLinearMap.baseChange ℂ x, P.lieInclusion.toLinearMap.baseChange ℂ y⁆
    induction x using TensorProduct.inductionOn with
    | tmul a X =>
        induction y using TensorProduct.inductionOn with
        | tmul b Y =>
            simp only [LieAlgebra.ExtendScalars.bracket_tmul, LinearMap.baseChange_tmul,
              LieHom.coe_toLinearMap, LieHom.map_lie]
        | add y₁ y₂ hy₁ hy₂ =>
            rw [lie_add (a ⊗ₜ[ℝ] X) y₁ y₂, map_add, hy₁, hy₂, map_add, lie_add]
    | add x₁ x₂ hx₁ hx₂ => simp only [add_lie, map_add, hx₁, hx₂]

@[simp]
theorem complexInclusion_tmul (P : CompactCentreDerivedProduct R) (a : ℂ)
    (X : P.derivedGroup.lieAlgebra) :
    P.complexInclusion (a ⊗ₜ[ℝ] X) = a ⊗ₜ[ℝ] P.lieInclusion X :=
  rfl

/-- Cartan and root data for the compact-centre product. The torus contributes a direct
summand to the Cartan and acts trivially on the roots and on the Weyl quotient. -/
structure CartanData (P : CompactCentreDerivedProduct R)
    (𝔱 : LieSubalgebra ℝ R.lieAlgebra) where
  cartan : LieSubalgebra ℝ P.derivedGroup.lieAlgebra
  cartan_compact : P.derivedGroup.IsCompactCartan cartan
  inclusion : cartan →ₗ[ℝ] 𝔱
  projection : 𝔱 →ₗ[ℝ] cartan
  inclusion_apply : ∀ X : cartan, (inclusion X : R.lieAlgebra) = P.lieInclusion X
  projection_apply : ∀ X : 𝔱, (projection X : P.derivedGroup.lieAlgebra) = P.lieProjection X
  /-- The group inclusion on the compact Cartan subgroups. -/
  cartanGroupInclusion : P.derivedGroup.compactCartanSubgroup cartan →* R.compactCartanSubgroup 𝔱
  cartanGroupInclusion_apply : ∀ b : P.derivedGroup.compactCartanSubgroup cartan,
    (cartanGroupInclusion b : G) = ((b : commutator G) : G)
  root_iff : ∀ α : cartan →ₗ[ℝ] ℂ,
    R.IsRoot 𝔱 (α.comp projection) ↔ P.derivedGroup.IsRoot cartan α
  roots_image : ∀ β : 𝔱 →ₗ[ℝ] ℂ, R.IsRoot 𝔱 β →
    ∃ α : cartan →ₗ[ℝ] ℂ, β = α.comp projection
  compact_root_iff : ∀ α : cartan →ₗ[ℝ] ℂ,
    R.IsCompactRoot 𝔱 (α.comp projection) ↔ P.derivedGroup.IsCompactRoot cartan α
  root_space_image : ∀ α : cartan →ₗ[ℝ] ℂ, α ≠ 0 →
    (P.derivedGroup.rootSpace cartan α).map P.complexInclusion.toLinearMap =
      R.rootSpace 𝔱 (α.comp projection)
  root_pairing : ∀ (lam : 𝔱 →ₗ[ℝ] ℂ) (α : cartan →ₗ[ℝ] ℂ),
    P.derivedGroup.IsRoot cartan α →
    R.rootPairing 𝔱 lam (α.comp projection) =
      P.derivedGroup.rootPairing cartan (lam.comp inclusion) α
  adjoint_inclusion : ∀ (d : commutator G) (Y : P.derivedGroup.complexLieAlgebra),
    R.complexAdjoint (d : G) (P.complexInclusion Y) =
      P.complexInclusion (P.derivedGroup.complexAdjoint d Y)
  /-- The map of Cartan normalizers induced by inclusion of the derived group. -/
  normalizerInclusion :
    weylNormalizer (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan) →*
    weylNormalizer (Subgroup.connectedComponentOfOne G) (R.compactCartanSubgroup 𝔱)
  normalizerInclusion_apply : ∀ n : weylNormalizer
      (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan),
    (normalizerInclusion n : G) = ((n : commutator G) : G)
  weylEquiv : P.derivedGroup.compactWeylGroup cartan ≃ R.compactWeylGroup 𝔱
  weylEquiv_mk : ∀ n : weylNormalizer (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan),
    weylEquiv (QuotientGroup.mk n) = QuotientGroup.mk (normalizerInclusion n)
  normalizer_preserves_cartan : ∀ n : weylNormalizer
      (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan),
    (∀ X ∈ 𝔱.toSubmodule, R.adjoint (normalizerInclusion n : G) X ∈ 𝔱.toSubmodule) ∧
    ∀ X ∈ 𝔱, R.adjoint (normalizerInclusion n : G)⁻¹ X ∈ 𝔱
  weylAct_restrict : ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan))
      (hn : ∀ X ∈ cartan, P.derivedGroup.adjoint (n : commutator G)⁻¹ X ∈ cartan)
      (lam : 𝔱 →ₗ[ℝ] ℂ),
    (R.weylAct 𝔱 (normalizerInclusion n : G) (normalizer_preserves_cartan n).2 lam).comp
        inclusion =
      P.derivedGroup.weylAct cartan (n : commutator G) hn (lam.comp inclusion)
  weyl_det : ∀ (n : weylNormalizer (Subgroup.connectedComponentOfOne (commutator G))
      (P.derivedGroup.compactCartanSubgroup cartan))
      (hn : ∀ X ∈ cartan.toSubmodule,
        P.derivedGroup.adjoint (n : commutator G) X ∈ cartan.toSubmodule),
    LinearMap.det ((R.adjoint (normalizerInclusion n : G)).toLinearMap.restrict
        (normalizer_preserves_cartan n).1) =
      LinearMap.det ((P.derivedGroup.adjoint (n : commutator G)).toLinearMap.restrict hn)

end CompactCentreDerivedProduct

/-- A connected group with compact centre is the finite central product of its connected
semisimple derived group and its central torus, with compatible Cartan and Haar data.
Borel–Wallach (2000), II.5.1 and proof of II.5.4, printed pp. 40–41. -/
def CompactCentreDerivedProductStatement (R : RealReductiveGroup 𝔸 G) : Prop :=
  ConnectedSpace G → IsCompact (Subgroup.center G : Set G) →
    ∃ P : CompactCentreDerivedProduct R,
      ∀ 𝔱 : LieSubalgebra ℝ R.lieAlgebra, R.IsCompactCartan 𝔱 → Nonempty (P.CartanData 𝔱)

end Langlands.RealReductive

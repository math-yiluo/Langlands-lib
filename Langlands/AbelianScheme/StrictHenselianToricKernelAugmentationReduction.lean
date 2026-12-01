import Langlands.AbelianScheme.StrictHenselianToricWeilOrthogonalityStatement
import Langlands.AbelianScheme.Tate.InvariantRationalPairingProof
import Langlands.AbelianScheme.Tate.GeometricPrimeAdicRankProof
import Langlands.AbelianScheme.StructureCohomologyVanishing
import Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits
import Langlands.LinearAlgebra.InvariantFormAugmentation
import Langlands.LinearAlgebra.AugmentationSubmoduleRank

/-! # The toric inclusion in the augmentation submodule from Weil-pairing orthogonality -/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits AlgebraicGeometry IsLocalRing
open scoped CategoryTheory.MonObj TensorProduct

set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option backward.defeqAttrib.useBackward true

namespace Langlands.LinearAlgebra

variable {K M G : Type*} [Field K] [AddCommGroup M] [Module K M] [Group G]

/-- Let `β` be an invariant bilinear form on a finite-dimensional linear representation,
nondegenerate on both sides. A vector orthogonal on the left to every fixed vector lies in the
augmentation submodule: the left orthogonal of the fixed vectors `V` has dimension
`dim M - dim V`, contains the augmentation submodule `I`, and `dim I = dim M - dim V`. -/
theorem mem_augmentation_of_forall_fixed_eq_zero [FiniteDimensional K M]
    (ρ : G →* (M ≃ₗ[K] M)) (β : M →ₗ[K] M →ₗ[K] K)
    (hβ : ∀ g x y, β (ρ g x) (ρ g y) = β x y)
    (hl : ∀ x, (∀ y, β x y = 0) → x = 0)
    (hr : ∀ y, (∀ x, β x y = 0) → y = 0)
    {x : M} (hx : ∀ y ∈ actionFixedSubmodule ρ, β x y = 0) :
    x ∈ actionAugmentationSubmodule ρ := by
  let V := actionFixedSubmodule ρ
  let Ψ : M →ₗ[K] Module.Dual K V := V.subtype.dualMap ∘ₗ β
  have hβsurj : Function.Surjective β := by
    refine (LinearMap.injective_iff_surjective_of_finrank_eq_finrank
      (Subspace.dual_finrank_eq).symm).1 ?_
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro y hy
    exact hl y fun z => by simpa using LinearMap.congr_fun hy z
  have hΨ : Function.Surjective Ψ :=
    (LinearMap.dualMap_surjective_of_injective V.injective_subtype).comp hβsurj
  have hIO : actionAugmentationSubmodule ρ ≤ LinearMap.ker Ψ := fun z hz => by
    rw [LinearMap.mem_ker]
    ext v
    exact invariantForm_augmentation_fixed_eq_zero ρ β hβ hz v.2
  have h1 := LinearMap.finrank_range_add_finrank_ker Ψ
  rw [LinearMap.range_eq_top.2 hΨ, finrank_top, Subspace.dual_finrank_eq] at h1
  have h2 := finrank_augmentation_add_finrank_fixed ρ β hβ hr
  have hEq : actionAugmentationSubmodule ρ = LinearMap.ker Ψ :=
    Submodule.eq_of_le_of_finrank_eq hIO (by
      change Module.finrank K (actionAugmentationSubmodule ρ) + Module.finrank K V = _ at h2
      omega)
  rw [hEq, LinearMap.mem_ker]
  ext v
  exact hx v v.2

end Langlands.LinearAlgebra

namespace Langlands.AbelianScheme

open Langlands.AlgebraicGeometry.FiniteEtale Langlands.AlgebraicGeometry.Picard
open Langlands.Scheme.Modules Langlands.GroupScheme

/-- The orthogonality of the toric part to the fixed part under the Weil pairings of the
polarizations of ample line bundles (`StrictHenselianToricWeilOrthogonalityStatement`)
implies the inclusion of the toric part in the augmentation submodule
(`StrictHenselianToricKernelAugmentationStatement`), at the same universe. -/
def StrictHenselianToricKernelAugmentationReductionStatement : Prop :=
  StrictHenselianToricWeilOrthogonalityStatement.{u} →
    StrictHenselianToricKernelAugmentationStatement.{u}

/-- Proof of `StrictHenselianToricKernelAugmentationReductionStatement`: the Weil pairing
along the Mumford polarization of an ample line bundle, made `ℚ_ℓ`-valued by a trivialization
of the twist, is a nondegenerate form on the rational Tate module, invariant under monodromy
because the strictly Henselian ring `W` contains the `ℓ`-power roots of unity. The left
orthogonal of the fixed part under such a form is the augmentation submodule. -/
theorem strictHenselianToricKernelAugmentationReduction :
    StrictHenselianToricKernelAugmentationReductionStatement.{u} := by
  intro hO W L _ _ _ _ _ _ _ _ A N ℓ _ hℓ rk t ht Ω _ _ s hu w
  -- the Mumford polarization of an ample line bundle
  let P : PolarizedFiniteLevel.Prerequisites.{u} :=
    ⟨pullbackTensorComparisonIsIso, mumfordBundlePicardZero, picardZeroUniversalBaseChange,
      picardZeroPullback, pullbackTensorComposition, pullbackTensorUnitCoherence,
      explicitPullbackTensorAssociativity, tensorMonoidalLeftUnitorComparison,
      pullbackTensorSymmetry, dualAbelianBaseChange, polarizationBaseChange⟩
  let Wd := PolarizedFiniteLevel.DualWitness.ofQuasiSeparated A
  obtain ⟨M, hM⟩ := GroupScheme.fieldAmpleExistence L A.toGrp A.smooth A.proper
    A.geometricallyConnected
  have hgeom : PolarizedFiniteLevel.GeometricallyAmpleBundle A M :=
    fun K _ _ t => fieldBaseChangeAmple L K t A.X.left A.X.hom M hM
  let lam := PolarizedFiniteLevel.lineBundleMumford P A Wd M
  have hpol : Wd.IsPolarization P lam :=
    PolarizedFiniteLevel.isPolarization_of_nsmul_mumford P A
      PolarizedFiniteLevel.algebraicallyClosedFieldPolarizationDivision Wd lam 1 one_pos M
      hgeom (one_nsmul _)
  have hℓΩ : (ℓ : Ω) ≠ 0 := by
    have h := (hu 1).map ((Scheme.ΓSpecIso (CommRingCat.of Ω)).hom.hom.comp s.appTop.hom)
    rw [map_natCast, pow_one] at h
    exact h.ne_zero
  -- its rational `ℓ`-adic Weil pairing is nondegenerate
  let e := primeRationalWeilAlongHomBilinearMap P.preservation P.composition P.unitCoherence
    P.associativity P.comparison P.symmetry P.stability Wd.hasDual Wd.geometry
    Wd.inverseBundle Wd.evaluation relativeFiniteWeilTransition (Over.mk s) ℓ lam
  have hnd : e.Nondegenerate :=
    primeRationalPolarizationWeilNondegeneracy P.preservation P.square P.universality
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      relativeFiniteWeilTransition (Spec (CommRingCat.of L)) A Wd.hasDual Wd.geometry
      Wd.inverseBundle Wd.evaluation lam hpol Ω s ℓ hℓΩ
  -- a trivialization of the rational twist
  obtain ⟨r⟩ := TateTwist.integralRankOne Ω ℓ inferInstance hℓΩ
  let c : TateTwist.Integral Γ((Over.mk s).left, ⊤) ℓ ≃ₗ[ℤ_[ℓ]] ℤ_[ℓ] :=
    (TateTwist.mapEquiv ℓ
      (Scheme.ΓSpecIso (CommRingCat.of Ω)).commRingCatIsoToRingEquiv).trans r.symm
  let φ : TateTwist.Rational Γ((Over.mk s).left, ⊤) ℓ ≃ₗ[ℚ_[ℓ]] ℚ_[ℓ] :=
    (LinearEquiv.baseChange ℤ_[ℓ] ℚ_[ℓ] _ _ c).trans
      (TensorProduct.AlgebraTensorModule.rid ℤ_[ℓ] ℚ_[ℓ] ℚ_[ℓ])
  -- monodromy fixes the `ℓ`-power roots of unity, since `L` contains them
  have : ∀ m : ℕ, IsFinite (mu (Spec (CommRingCat.of L)) (ℓ ^ m)).X.hom := fun m =>
    TateTwist.Geometry.InvertibleOrders.finite _ (ℓ ^ m)
      (pow_pos (Fact.out : ℓ.Prime).pos m) (hu m)
  have : ∀ m : ℕ, Etale (mu (Spec (CommRingCat.of L)) (ℓ ^ m)).X.hom := fun m =>
    TateTwist.Geometry.InvertibleOrders.etale _ (ℓ ^ m)
      (pow_pos (Fact.out : ℓ.Prime).pos m) (hu m)
  have hζ : ∀ m : ℕ, ∃ ζ : L, IsPrimitiveRoot ζ (ℓ ^ m) := by
    intro m
    have hm : IsUnit ((ℓ ^ m : ℕ) : W) := by simpa using hℓ.pow m
    obtain ⟨ζ, hζ⟩ :=
      Langlands.CommutativeAlgebra.StrictlyHenselianKummerUnits.exists_isPrimitiveRoot
        hm (pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero)
    exact ⟨algebraMap W L ζ, hζ.map_of_injective (IsFractionRing.injective W L)⟩
  have htw : ∀ (m : ℕ) (g : FundamentalGroup s (geometricFiberFinite s))
      (z : TateTwist.Level Ω (ℓ ^ m)),
      TateTwist.Geometry.levelMonodromy s (geometricFiberFinite s) (ℓ ^ m) g z = z := by
    intro m g z
    have : NeZero (ℓ ^ m) := ⟨pow_ne_zero m (Fact.out : ℓ.Prime).ne_zero⟩
    obtain ⟨ζ, hζ⟩ := hζ m
    exact TateTwist.Geometry.levelMonodromy_eq_self_of_isPrimitiveRoot s
      (geometricFiberFinite s) (ℓ ^ m) hζ g z
  -- the rational Tate module is finite dimensional
  obtain ⟨d, hd⟩ := exists_hasRelativeDimension_of_field A
  have hℓL : IsUnit (ℓ : Γ(Spec (.of L), ⊤)) := by simpa using hu 1
  have : FiniteDimensional ℚ_[ℓ] (Tate.PrimeAdic.Rational A (Over.mk s) ℓ) :=
    (Tate.PrimeAdic.geometricPrimeAdicRank _ A d hd ℓ hℓL Ω s).2.1
  -- the invariant nondegenerate form and the orthogonality hypothesis
  refine LinearAlgebra.mem_augmentation_of_forall_fixed_eq_zero
    (Tate.PrimeAdic.rationalMonodromyRepresentation s (geometricFiberFinite s)
      torsionFiniteEtale A ℓ hu) (e.compr₂ φ.toLinearMap) (fun g x y => ?_)
    (fun x hx => hnd.1 x fun y => ?_) (fun y hy => hnd.2 y fun x => ?_) (fun v hv => ?_)
  · change φ (e _ _) = φ (e x y)
    congr 1
    exact primeRationalWeilAlongHomBilinearMap_rationalMonodromyMap P.preservation
      P.composition P.unitCoherence P.associativity P.comparison P.symmetry P.stability
      Wd.hasDual Wd.geometry Wd.inverseBundle Wd.evaluation relativeFiniteWeilTransition s
      (geometricFiberFinite s) torsionFiniteEtale ℓ hu htw lam g x y
  · exact (LinearEquiv.map_eq_zero_iff φ).mp (hx y)
  · exact (LinearEquiv.map_eq_zero_iff φ).mp (hy x)
  · have h0 : e _ v = 0 :=
      hO W L A N ℓ hℓ rk t ht Ω s hu w P relativeFiniteWeilTransition M hM v hv
    change φ (e _ v) = 0
    rw [h0, map_zero]

end Langlands.AbelianScheme

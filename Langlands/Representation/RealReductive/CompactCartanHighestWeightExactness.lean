import Langlands.Representation.Archimedean.GKModulePi
import Langlands.Representation.RealReductive.CompactCartanKRootBasis
import Langlands.Representation.RealReductive.CompactCartanTensorWeights
import Langlands.Representation.RealReductive.PairCompatibleProof
import Langlands.Representation.RealReductive.StandardModules.GrothendieckGroup
import Langlands.Representation.CompactFiniteTensorRepresentation

/-! # Exactness of compact highest-weight spaces -/

noncomputable section

open Langlands.Archimedean
open Langlands.Representation (HasContinuousFiniteOrbits)
open scoped TensorProduct

set_option autoImplicit false

namespace Langlands.RealReductive.GKModule

attribute [local instance 100] LieRing.ofAssociativeRing

universe u v w w'

variable {A : Type u} [Ring A] [Algebra ℝ A] [FiniteDimensional ℝ A] [TopologicalSpace A]
  [IsModuleTopology ℝ A] {G : Type v} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  {R : RealReductiveGroup A G} {𝔱 : LieSubalgebra ℝ R.lieAlgebra}
  {X : GKModule.{u, v, w} R} {Y : GKModule.{u, v, w'} R}
  {f : X.Space →ₗ[ℂ] Y.Space}
  (Δ : Set (𝔱 →ₗ[ℝ] ℂ)) (ν : 𝔱 →ₗ[ℝ] ℂ)

local notation "H[" V "]" =>
  R.compactCartanHighestWeightSpace (R.compactPositiveRoots Δ) (GKModule.lieAction V) ν

private theorem map_mem_highestWeightSpace (hf : X.IsIntertwiner Y f) {x : X.Space}
    (hx : x ∈ H[X]) : f x ∈ H[Y] := by
  obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx
  refine R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩
  · intro T
    rw [← hf.2, R.mem_compactCartanWeightSpace.mp hw T, map_smul]
  · intro α hα Z hZ
    rw [← hf.2, hk α hα Z hZ, map_zero]

/-- Restriction of an intertwiner to the compact highest-weight space of weight `ν`. -/
def compactHighestWeightMap (hf : X.IsIntertwiner Y f) : H[X] →ₗ[ℂ] H[Y] :=
  (f.domRestrict H[X]).codRestrict H[Y] fun x => map_mem_highestWeightSpace Δ ν hf x.property

private theorem mem_highestWeightSpace_of_injOn (h𝔱 : R.IsCompactCartan 𝔱)
    (hf : X.IsIntertwiner Y f) {S : Submodule ℂ X.Space}
    (hS : ∀ Z ∈ R.kAlgebra, ∀ x ∈ S, X.lieAction Z x ∈ S)
    (hinj : Set.InjOn f S) {x : X.Space} (hx : x ∈ S) (hx' : f x ∈ H[Y]) : x ∈ H[X] := by
  obtain ⟨hw, hk⟩ := R.mem_compactCartanHighestWeightSpace.mp hx'
  refine R.mem_compactCartanHighestWeightSpace.mpr
    ⟨R.mem_compactCartanWeightSpace.mpr ?_, ?_⟩
  · intro T
    have hT : ((1 : ℂ) ⊗ₜ[ℝ] (T : R.lieAlgebra)) ∈ R.kAlgebra :=
      R.complexCartanSubalgebra_le_kAlgebra h𝔱 (R.complexCartanOne T).property
    exact hinj (hS _ hT x hx) (S.smul_mem _ hx)
      (by rw [hf.2, R.mem_compactCartanWeightSpace.mp hw T, map_smul])
  · intro α hα Z hZ
    exact hinj (hS Z (hα.2.2 hZ) x hx) (S.zero_mem)
      (by rw [hf.2, hk α hα Z hZ, map_zero])

theorem compactHighestWeightMap_injective (hf : X.IsIntertwiner Y f)
    (hinj : Function.Injective f) : Function.Injective (compactHighestWeightMap Δ ν hf) :=
  fun _ _ h => Subtype.ext (hinj (congrArg Subtype.val h))

/-- A surjective Harish-Chandra intertwiner lifts compact highest-weight vectors. -/
theorem compactHighestWeightMap_surjective (h𝔱 : R.IsCompactCartan 𝔱)
    (hf : X.IsIntertwiner Y f) (hsurj : Function.Surjective f) :
    Function.Surjective (compactHighestWeightMap Δ ν hf) := by
  let : CompactSpace R.maximalCompact := isCompact_iff_compactSpace.mp R.isCompact_maximalCompact
  let : X.compactAction.IsSemisimpleRepresentation :=
    HasContinuousFiniteOrbits.isSemisimple ⟨X.compatible.1, X.compatible.2.1⟩
  let N : Subrepresentation X.compactAction :=
    ⟨LinearMap.ker f, fun k x hx => by
      rw [LinearMap.mem_ker, hf.1, LinearMap.mem_ker.mp hx, map_zero]⟩
  obtain ⟨C, hC⟩ := exists_isCompl N
  have hsup : LinearMap.ker f ⊔ C.toSubmodule = ⊤ :=
    congrArg Subrepresentation.toSubmodule hC.sup_eq_top
  have hinf : C.toSubmodule ⊓ LinearMap.ker f = ⊥ :=
    congrArg Subrepresentation.toSubmodule hC.symm.inf_eq_bot
  have hinj : Set.InjOn f C.toSubmodule :=
    LinearMap.disjoint_ker_iff_injOn.mp (disjoint_iff_inf_le.mpr hinf.le)
  have hS (Z : R.complexLieAlgebra) (hZ : Z ∈ R.kAlgebra) (x : X.Space)
      (hx : x ∈ C.toSubmodule) : X.lieAction Z x ∈ C.toSubmodule :=
    FiniteVectors.orbitSpan_le X.compactAction x C hx
      (X.compatible.lie_mem_orbitSpan R.harishChandraPair_isCompatible hZ x)
  intro y
  obtain ⟨z, hz⟩ := hsurj (y : Y.Space)
  have hz' : z ∈ LinearMap.ker f ⊔ C.toSubmodule := hsup ▸ Submodule.mem_top
  obtain ⟨n, hn, x, hx, rfl⟩ := Submodule.mem_sup.mp hz'
  have hfx : f x = (y : Y.Space) := by
    simpa only [map_add, LinearMap.mem_ker.mp hn, zero_add] using hz
  refine ⟨⟨x, mem_highestWeightSpace_of_injOn Δ ν h𝔱 hf hS hinj hx ?_⟩, Subtype.ext hfx⟩
  rw [hfx]
  exact y.property

variable {Y : GKModule.{u, v, w} R} {f : X.Space →ₗ[ℂ] Y.Space}
  {Z : GKModule.{u, v, w} R} {g : Y.Space →ₗ[ℂ] Z.Space}

/-- The compact highest-weight spaces of a short exact sequence are exact. -/
theorem compactHighestWeightMap_exact (h𝔱 : R.IsCompactCartan 𝔱) (hex : IsShortExact f g) :
    Function.Exact (compactHighestWeightMap Δ ν hex.1) (compactHighestWeightMap Δ ν hex.2.1) := by
  have h := LinearMap.exact_iff.mpr hex.2.2.2.2.symm
  intro y
  constructor
  · intro hy
    obtain ⟨x, hx⟩ := (h (y : Y.Space)).mp (congrArg Subtype.val hy)
    have hx' : f x ∈ H[Y] := hx.symm ▸ y.property
    have hw := mem_highestWeightSpace_of_injOn Δ ν h𝔱 hex.1
      (S := ⊤) (fun _ _ _ _ => Submodule.mem_top) hex.2.2.1.injOn Submodule.mem_top hx'
    exact ⟨⟨x, hw⟩, Subtype.ext hx⟩
  · rintro ⟨x, rfl⟩
    exact Subtype.ext ((h (f x)).mpr ⟨x, rfl⟩)

/-- Compact highest-weight multiplicities add in short exact sequences when the middle
highest-weight space is finite-dimensional. -/
theorem compactHighestWeightSpace_finrank_of_shortExact (h𝔱 : R.IsCompactCartan 𝔱)
    [FiniteDimensional ℂ H[Y]] (hex : IsShortExact f g) :
    Module.finrank ℂ H[Y] = Module.finrank ℂ H[X] + Module.finrank ℂ H[Z] := by
  have hf := compactHighestWeightMap_injective Δ ν hex.1 hex.2.2.1
  have hg := compactHighestWeightMap_surjective Δ ν h𝔱 hex.2.1 hex.2.2.2.1
  have h := (compactHighestWeightMap Δ ν hex.2.1).finrank_range_add_finrank_ker
  rw [LinearMap.range_eq_top.mpr hg, finrank_top,
    (compactHighestWeightMap_exact Δ ν h𝔱 hex).linearMap_ker_eq,
    LinearMap.finrank_range_of_inj hf] at h
  simpa only [add_comm] using h.symm

end Langlands.RealReductive.GKModule

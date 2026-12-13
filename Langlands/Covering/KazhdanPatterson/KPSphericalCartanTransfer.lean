import Langlands.Covering.KazhdanPatterson.KPSphericalBasisNormalization
import Langlands.Covering.KazhdanPatterson.KPLinearSphericalModel
import Langlands.BruhatTits.SpecialCompact.GeneralLinearIntegralCartanProof
import Mathlib.LinearAlgebra.Basis.VectorSpace

/-! # The linear transfer on spherical Cartan bases -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative Module
open NormalizedTwoCocycle.Extension (projection sectionMap inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

local notation "v" => ValuativeRel.valuation F

section Models

variable {E C E' C' : Type*} [Group E] [Group C] [Group E'] [Group C']
variable (M : CoverSphericalModel (ValuativeRel.valuation F) m E C)
  (M' : CoverSphericalModel (ValuativeRel.valuation F) m E' C')

local notation "S" => sphericalHeckeSubmodule M.κ.range M.ζ M.χ
local notation "S'" => sphericalHeckeSubmodule M'.κ.range M'.ζ M'.χ

/-- Transfer between spherical Hecke subspaces by matching normalized Cartan indices. -/
def normalizedCartanEquiv : S ≃ₗ[ℂ] S' :=
  M.normalizedCartanBasis.equiv M'.normalizedCartanBasis (Equiv.refl _)

/-- The two normalized Cartan bases induce a linear isomorphism of their Hecke subspaces.
Its linear extension to the spaces of all functions sends each indexed basis element to
the basis element with the same index. -/
theorem exists_normalizedCartanTransfer :
    ∃ T : (E → ℂ) →ₗ[ℂ] (E' → ℂ), Set.BijOn T (S : Set (E → ℂ)) (S' : Set (E' → ℂ)) ∧
      ∀ b, T (M.normalizedCartanFunction b) = M'.normalizedCartanFunction b := by
  let e : S ≃ₗ[ℂ] S' := normalizedCartanEquiv M M'
  let f : S →ₗ[ℂ] (E' → ℂ) := (S').subtype.comp e.toLinearMap
  obtain ⟨T, hT⟩ := f.exists_extend
  have hval (x : S) : T x.val = (e x).val :=
    DFunLike.congr_fun hT x
  refine ⟨T, ⟨?_, ?_, ?_⟩, ?_⟩
  · intro x hx
    rw [hval ⟨x, hx⟩]
    exact (e ⟨x, hx⟩).property
  · intro x hx y hy hxy
    exact congrArg Subtype.val (e.injective (Subtype.ext
      ((hval ⟨x, hx⟩).symm.trans (hxy.trans (hval ⟨y, hy⟩)))))
  · intro y hy
    let x := e.symm ⟨y, hy⟩
    refine ⟨x.val, x.property, ?_⟩
    rw [hval x]
    exact congrArg Subtype.val (e.apply_symm_apply ⟨y, hy⟩)
  · intro b
    rw [← M.normalizedCartanBasis_apply, hval, ← M'.normalizedCartanBasis_apply]
    exact congrArg Subtype.val (Basis.equiv_apply _ _ _ _)

end Models

section Cover

variable {n : ℕ} [NeZero n] {σ : CentralTwoCocycle (GeneralLinear (m + 1) F) (rootsOfUnity n F)}
  {D : LocalSplitData (projection σ)} {hn : (n : F) ≠ 0}
  (hD : IsKPNormalizedIntegralSplitData σ D hn)
  (hζ : (primitiveRoots n F).Nonempty) (hn1 : LocalField.residueNormalizedAbsoluteValue F (n : F) = 1)
  (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
  (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ)
  (hH : H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹)
  (hσ : ∀ a b : Fin (m + 1) → Fˣ, σ (diagonalUnits a, diagonalUnits b) = torusPairing H c a b)
  (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
  (χt : Subgroup.center σ.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ)
  (hε : ∀ a : rootsOfUnity n F, χt ⟨inl σ a, σ.inl_mem_center a⟩ = ε.val a)
  (hunr : ∀ z : Subgroup.center σ.Extension, z.val ∈ D.lift.range → χt z = 1)
  (hχ : ∀ z, χt ⟨scalarPowerLift σ n z, scalarPowerLift_mem_center σ n hA z⟩ = χ z)

local notation "π" => GroupScheme.SplitTorusValuation.uniformizerUnit F
local notation "K" => GeneralLinearGroup.integralSubgroup (Fin (m + 1)) (FML.ringOfIntegers F)
local notation "Kt" => D.lift.range
local notation "Zt" => Subgroup.subtype (Subgroup.center σ.Extension)
local notation "TorusLift" => kpSphericalDiagonalLift H c hA hσ

include hD hζ hn1 hH hσ hε hunr hχ in
/-- The basis prescription for the tame cover defines a linear bijection of spherical Hecke
spaces and supplies the prescribed coset functions for all diagonals. -/
theorem kpSphericalCartanTransfer :
    let IsBasis := fun a φ => IsSphericalCosetFunction K GeneralLinear.scalar χ (diagonalUnits a)
      (kpDiagonalHalfModulus F a) φ
    let IsCoverBasis := fun a φ =>
      IsSphericalCosetFunction Kt Zt χt (sectionMap σ (diagonalUnits (a ^ n)))
        (kpDiagonalHalfModulus F (a ^ n)) φ
    let Hecke := {φ | IsSphericalHeckeFunction K GeneralLinear.scalar χ φ}
    let CoverHecke := {φ | IsSphericalHeckeFunction Kt Zt χt φ}
    (∀ a, ∃ φ, IsBasis a φ) ∧ (∀ a, ∃ φt, IsCoverBasis a φt) ∧
    (∀ φt ∈ CoverHecke, φt ∈ Submodule.span ℂ {φ' | ∃ a, IsCoverBasis a φ'}) ∧
    ∃ T : (GeneralLinear (m + 1) F → ℂ) →ₗ[ℂ] (σ.Extension → ℂ),
      (∀ a φ φt, Monotone (fun i => LocalField.residueNormalizedAbsoluteValue F (a i : F)) →
        IsBasis a φ → IsCoverBasis a φt → T φ = φt) ∧ Set.BijOn T Hecke CoverHecke := by
  dsimp only
  have hπ := BruhatTits.SpecialCompact.uniformizerUnit_isUniformizingElement F
  let M := linearSphericalModel hπ χ (kpSphericalLinearCharacter_unramified hD hA χt χ hunr hχ)
  let Mt := kpCoverSphericalModel hD hζ hn1 hA H c hH hσ hπ ε χt hε hunr
  have hK : M.κ.range = K := by
    change (integralSubgroup (FML.ringOfIntegers F) m).subtype.range = K
    rw [Subgroup.range_subtype, integralSubgroup_eq_entrywise]
  have hKt : Mt.κ.range = Kt := range_kpSphericalIntegralLift hD
  have hL (b : Fin (m + 1) → ℤ) :
      diagonalUnits (uniformizerDiagonal M.ϖ b) = M.t (ofAdd b) := rfl
  have hLt (b : Fin (m + 1) → ℤ) :
      TorusLift (uniformizerDiagonal Mt.ϖ b) = Mt.t (ofAdd b) := rfl
  have hu (u : Fin (m + 1) → Fˣ) (hu : ∀ i, u i ∈ FML.unitGroup F) :
      diagonalUnits u ∈ M.κ.range := by
    rw [hK]
    exact (diagonalUnits_mem_integralSubgroup_iff u).2 hu
  have hut (u : Fin (m + 1) → Fˣ) (hu : ∀ i, u i ∈ FML.unitGroup F) :
      TorusLift u ∈ Mt.κ.range := kpSphericalDiagonalLift_mem_range hD H c hA hσ hu
  have hnM : M.n = 1 := rfl
  have hnMt : Mt.n = n := rfl
  have hζM : M.ζ = GeneralLinear.scalar := rfl
  have hζMt : Mt.ζ = Zt := rfl
  have hχM : M.χ = χ := rfl
  have hχMt : Mt.χ = χt := rfl
  have hφt (b : SphericalDominantExponents m) :
      IsSphericalCosetFunction Kt Zt χt (sectionMap σ (diagonalUnits ((uniformizerDiagonal π b.val) ^ n)))
        (kpDiagonalHalfModulus F ((uniformizerDiagonal π b.val) ^ n)) (Mt.normalizedCartanFunction b) := by
    have hb := Mt.isSphericalCosetFunction_normalizedCartanFunction b
    rw [← hLt, kpSphericalDiagonalLift_apply, hKt, hζMt, hχMt, hnMt] at hb
    exact hb
  obtain ⟨T, hbij, hT⟩ := exists_normalizedCartanTransfer M Mt
  refine ⟨?_, ?_, ?_, T, ?_, ?_⟩
  · intro a
    simpa only [hK, hζM, hχM, hnM, pow_one] using
      M.sphericalCosetFunction_exists_diagonal diagonalUnits hL hu a
  · intro a
    simpa only [hKt, hζMt, hχMt, hnMt, kpSphericalDiagonalLift_apply] using
      Mt.sphericalCosetFunction_exists_diagonal TorusLift hLt hut a
  · intro φt hφ
    have hs : φt ∈ sphericalHeckeSubmodule Mt.κ.range Mt.ζ Mt.χ := by
      change IsSphericalHeckeFunction Mt.κ.range Mt.ζ Mt.χ φt
      rwa [hKt, hζMt, hχMt]
    have hspan : φt ∈ Submodule.span ℂ (Set.range Mt.normalizedCartanFunction) := by
      rw [← Mt.span_sphericalCartanFunction
        (fun b => kpDiagonalHalfModulus F ((uniformizerDiagonal π b.val) ^ n))
        (fun b => kpDiagonalHalfModulus_ne_zero _)] at hs
      exact hs
    apply Submodule.span_mono _ hspan
    rintro _ ⟨b, rfl⟩
    exact ⟨uniformizerDiagonal π b.val, hφt b⟩
  · intro a φ φt ha hφ hφt'
    obtain ⟨b, l, u, hu', he⟩ :=
      exists_normalized_uniformizerDiagonal_mul hπ (LocalField.ord_uniformizer F) ha
    have h₁ : IsSphericalCosetFunction M.κ.range M.ζ M.χ (diagonalUnits a)
        (kpDiagonalHalfModulus F (a ^ M.n)) φ := by
      simpa only [hK, hζM, hχM, hnM, pow_one] using hφ
    have ht : IsSphericalCosetFunction Mt.κ.range Mt.ζ Mt.χ (TorusLift a)
        (kpDiagonalHalfModulus F (a ^ Mt.n)) φt := by
      simpa only [hKt, hζMt, hχMt, hnMt, kpSphericalDiagonalLift_apply] using hφt'
    have hscalar : M.χ (M.tC ^ l) = Mt.χ (Mt.tC ^ l) := by
      rw [map_zpow, map_zpow]
      exact congrArg (fun z : ℂˣ => z ^ l) (hχ π).symm
    rw [M.sphericalCosetFunction_eq_smul_normalizedCartanFunction diagonalUnits hL hu b l hu' he h₁,
      Mt.sphericalCosetFunction_eq_smul_normalizedCartanFunction TorusLift hLt hut b l hu' he ht,
      map_smul, hT, hscalar]
  · change Set.BijOn T
      (sphericalHeckeSubmodule K GeneralLinear.scalar χ : Set (GeneralLinear (m + 1) F → ℂ))
      (sphericalHeckeSubmodule Kt Zt χt : Set (σ.Extension → ℂ))
    simpa only [hK, hζM, hχM, hKt, hζMt, hχMt] using hbij

end Cover

end Langlands.KazhdanPatterson

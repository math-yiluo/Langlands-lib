import Langlands.Covering.KazhdanPatterson.KPSphericalCoverRecursion
import Langlands.Covering.KazhdanPatterson.KPSphericalCartanTransfer

/-! # Spherical Hecke transfer in positive rank -/

noncomputable section

namespace Langlands.KazhdanPatterson

open GeneralLinear GeneralLinear.Iwasawa Conductor Multiplicative Module
open NormalizedTwoCocycle.Extension (projection sectionMap inl)

attribute [local instance] trivialCoefficientAction

variable {F : Type*} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
  {m : ℕ}

/-- The spherical transfer conclusions for a fixed cocycle and central characters. -/
def HasKPSphericalTransfer {r n : ℕ}
    (G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F)) (D : LocalSplitData (projection G))
    (χt : Subgroup.center G.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ) : Prop :=
    let K := GeneralLinearGroup.integralSubgroup (Fin r) (FML.ringOfIntegers F)
    let Kt : Subgroup G.Extension := D.lift.range
    let Zt := (Subgroup.center G.Extension).subtype
    let t : (Fin r → Fˣ) → G.Extension := fun a => sectionMap G (diagonalUnits (a ^ n))
    let IsBasis (a : Fin r → Fˣ) (φ : GeneralLinear r F → ℂ) : Prop :=
      IsSphericalCosetFunction K GeneralLinear.scalar χ (diagonalUnits a)
        (kpDiagonalHalfModulus F a) φ
    let IsCoverBasis (a : Fin r → Fˣ) (φt : G.Extension → ℂ) : Prop :=
      IsSphericalCosetFunction Kt Zt χt (t a) (kpDiagonalHalfModulus F (a ^ n)) φt
    let Hecke : Set (GeneralLinear r F → ℂ) :=
      {φ | IsSphericalHeckeFunction K GeneralLinear.scalar χ φ}
    let CoverHecke : Set (G.Extension → ℂ) := {φt | IsSphericalHeckeFunction Kt Zt χt φt}
    -- Cartan representatives `diag(ϖ^{f₁}, …, ϖ^{f_r})` up to units have `f₁ ≥ ⋯ ≥ f_r`.
    let IsDominant (a : Fin r → Fˣ) : Prop :=
      ∀ i j : Fin r, i ≤ j → LocalField.residueNormalizedAbsoluteValue F (a i : F) ≤
        LocalField.residueNormalizedAbsoluteValue F (a j : F)
    -- Theorem 3.3 (i), and its case `n = 1` for `GL_r(F)`.
    (∀ a, ∃ φ, IsBasis a φ) ∧ (∀ a, ∃ φt, IsCoverBasis a φt) ∧
    (∀ φt ∈ CoverHecke, φt ∈ Submodule.span ℂ {φ' | ∃ a, IsCoverBasis a φ'}) ∧
    -- Theorem 3.3 (ii).
    (∀ φt ∈ CoverHecke, ∀ ψt ∈ CoverHecke,
      sphericalConvolution Kt Zt φt ψt = sphericalConvolution Kt Zt ψt φt) ∧
    -- Theorem 3.4.
    ∃ T : (GeneralLinear r F → ℂ) →ₗ[ℂ] (G.Extension → ℂ),
      (∀ a φ φt, IsDominant a → IsBasis a φ → IsCoverBasis a φt → T φ = φt) ∧
      Set.BijOn T Hecke CoverHecke ∧
      ∀ φ ∈ Hecke, ∀ ψ ∈ Hecke,
        T (sphericalConvolution K GeneralLinear.scalar φ ψ) =
          sphericalConvolution Kt Zt (T φ) (T ψ)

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
set_option maxHeartbeats 800000 in
/-- Transfer in positive rank for any normalized tame cover with the given torus cocycle. -/
theorem kpSphericalPositiveTransfer : HasKPSphericalTransfer σ D χt χ := by
  unfold HasKPSphericalTransfer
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
  have hχM : M.χ = χ := rfl
  have hχMt : Mt.χ = χt := rfl
  have hζM : M.ζ = GeneralLinear.scalar := rfl
  have hζMt : Mt.ζ = Zt := rfl
  let := D.topology
  let := D.isTopologicalGroup
  let := LocalFieldTopology.t2Space F
  have hco : IsCompact (Mt.κ.range : Set σ.Extension) ∧ IsOpen (Mt.κ.range : Set σ.Extension) := by
    rw [hKt]
    exact hD.compact_open
  have ho : FML.ord F (π : F) = 1 := LocalField.ord_uniformizer F
  have hur := kpSphericalLinearCharacter_unramified hD hA χt χ hunr hχ
  have hcomp := M.comparison_of_recursion Mt
    (CoverSphericalModel.linear_recursion hπ ho χ hur)
    (kpCover_recursion hD hζ hn1 hA H c hH hσ hπ ε χt hε hunr) (hχ π).symm hnM rfl ho hco.1 hco.2
  have hc : IsCompact (integralSubgroup (FML.ringOfIntegers F) m : Set (GeneralLinear (m+1) F)) := by
    rw [integralSubgroup_eq_entrywise]
    exact GeneralLinearGroup.isCompact_integralSubgroup _ _
      (IsNonarchimedeanLocalField.isCompact_closedBall F 1)
  obtain ⟨T, hbij, hT, hmul, hcomm⟩ :=
    IsCartanEigenvalueComparison.of_linear Mt hco.1 hco.2 ho χ hur hc hcomp
  obtain ⟨ha, hat, hs, _⟩ := kpSphericalCartanTransfer hD hζ hn1 hA H c hH hσ ε χt χ hε hunr hχ
  refine ⟨ha, hat, hs, ?_, T, ?_, ?_, ?_⟩
  · intro φ hφ ψ hψ
    rw [← hKt] at hφ hψ ⊢
    exact hcomm φ hφ ψ hψ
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
    rw [← hK, ← hKt]
    exact hbij
  · intro φ hφ ψ hψ
    rw [← hK] at hφ hψ
    rw [← hK, ← hKt]
    exact hmul φ hφ ψ hψ

end Langlands.KazhdanPatterson

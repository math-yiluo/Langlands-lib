import Langlands.Covering.KazhdanPatterson.KPHeckeIntegralStatement

/-! # Orbital transfer for the full tame spherical Hecke algebra -/
noncomputable section
set_option autoImplicit false
namespace Langlands.KazhdanPatterson
open NormalizedTwoCocycle.Extension (inl projection sectionMap)
open GeneralLinear.Iwasawa (diagonalUnits)
attribute [local instance] trivialCoefficientAction

/-- The local identity of Flicker–Kazhdan, Theorem 19, expressed with the
normalized Cartan transfer and the twisted star map. -/
def KPSphericalOrbitalTransferStatement : Prop :=
  ∀ (F : Type) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0),
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    ∀ (hA : ∀ a : rootsOfUnity n F, a ^ n = 1) (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (r : ℕ), 2 ≤ r → ∀ (c : ℤ)
      (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let G : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F) :=
      (steinbergKPCocycle hc ψ n hn hA H 0).pointwiseMul (determinantTwist H c)
    ∀ (D : LocalSplitData (projection G)), IsKPNormalizedIntegralSplitData G D hn →
    ∀ (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
      (χt : Subgroup.center G.Extension →* ℂˣ) (χ : Fˣ →* ℂˣ),
    (∀ a : rootsOfUnity n F, χt ⟨inl G a, G.inl_mem_center a⟩ = ε.val a) →
    (∀ z : Subgroup.center G.Extension, (z : G.Extension) ∈ D.lift.range → χt z = 1) →
    (∀ z : Fˣ, χt ⟨scalarPowerLift G n z, scalarPowerLift_mem_center G n hA z⟩ = χ z) →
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
    let IsDominant (a : Fin r → Fˣ) : Prop :=
      ∀ i j : Fin r, i ≤ j → LocalField.residueNormalizedAbsoluteValue F (a i : F) ≤
        LocalField.residueNormalizedAbsoluteValue F (a j : F)
    ∀ T : (GeneralLinear r F → ℂ) →ₗ[ℂ] (G.Extension → ℂ),
      (∀ a φ φt, IsDominant a → IsBasis a φ → IsCoverBasis a φt → T φ = φt) →
      ∀ φ ∈ Hecke, ∀ x : GeneralLinear r F, JacquetLanglands.IsRegularSemisimple (x ^ n) →
        KPHeckeIntegralIdentity G φ (T φ) x
          (kpTwistedStarMap hn (steinbergKPCocycle hc ψ n hn hA H 0) H c x)

end Langlands.KazhdanPatterson

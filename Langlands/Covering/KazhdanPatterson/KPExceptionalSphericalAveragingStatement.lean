import Langlands.Covering.KazhdanPatterson.KPExceptionalFixedVectorStatement
import Langlands.Covering.KazhdanPatterson.KPPlaceSplitIntertwiners

/-! # The spherical averaging formula for the unramified exceptional representation -/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open GeneralLinear (BlockShape)
open NormalizedTwoCocycle.Extension (projection)
open MeasureTheory

attribute [local instance] trivialCoefficientAction

universe u

/-- Kazhdan–Patterson, Theorem I.4.3, at a fixed cover: for the image `V₀(ω')` of the actual
    longest-element standard integral at an unramified normalized exceptional character, every
    vector `v₀` fixed by the normalized integral lift `K*` satisfies
    `∫_{N*₊ ∩ K*} π₀(n z) v₀ dn = (^{w₀}ω)(z) δ_B^{1/2}(z) v₀` for every weakly dominant `z` in the
    centre of the covered torus, with `dn` the Haar probability measure on the lift
    `N*₊ ∩ K*` of `N₊(𝒪)`. The vector identity is stated after applying an arbitrary linear
    functional `ℓ`. -/
def KPExceptionalSphericalAveragingAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear r F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin r → Fˣ, σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F)),
    IsKPNormalizedIntegralSplitData σ D hn →
    ∀ P : KPPrincipalSeriesCharacter σ D ε,
      IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
      IsKPUnramifiedCentralCharacter σ H c hA hσ P.centralCharacter →
      IsKPNormalizedCentralCharacter σ D P.centralCharacter →
      ∀ (g : σ.Extension) (hg : projection σ g = GeneralLinear.permutation r F Fin.revPerm),
        g ∈ D.lift.range →
        letI := D.topology
        let U := kpIntertwiningSubgroup σ D hn g
        letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
        let Q := P.weylTwist hg
        ∀ (μ : Measure U), μ.IsHaarMeasure →
          ∀ I : KPPrincipalSeriesIntertwiner hn P Q, HasKPIntertwiningIntegral hn P hg μ I →
            let E := kpPrincipalSeriesIntertwinerImage hn I
            let N₀ : Subgroup σ.Extension := kpBorelRadical D hn ⊓ D.lift.range
            letI : MeasurableSpace N₀ := borel N₀
            ∀ (μN : Measure N₀), μN.IsHaarMeasure → IsProbabilityMeasure μN →
            ∀ v₀ ∈ fixedVectors E.obj.representation D.lift.range,
            ∀ z : Subgroup.center (leviPreimage (BlockShape.singletons r) σ),
              (∀ i j : Fin r, i < j → LocalField.residueNormalizedAbsoluteValue F
                ((kpTorusCoordinates σ z.val i : F) / (kpTorusCoordinates σ z.val j : F)) ≤ 1) →
              ∀ ℓ : Module.Dual ℂ E.obj,
                ∫ k : N₀, ℓ (E.obj.representation ((k : σ.Extension) * z.val.val) v₀) ∂μN =
                  (Q.centralCharacter z : ℂ) * (kpBorelHalfModulus D hn z.val : ℂ) * ℓ v₀

/-- Kazhdan–Patterson, Theorem I.4.3: the spherical averaging formula for the unramified
    exceptional representation, for the covers `steinbergKPCocycle` of `GL_r(F)` over a
    nonarchimedean local field with `|n|_F = 1`. -/
def KPExceptionalSphericalAveragingStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ) (hc : (typeASteinbergProjection r F).ker ≤ Subgroup.center (TypeASteinbergGroup r F))
      (ψ : (typeASteinbergProjection r F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) → 0 < r →
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalSphericalAveragingAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson

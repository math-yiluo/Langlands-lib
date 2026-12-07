import Langlands.HarmonicAnalysis.UnitConjugation.InnerFormEllipticGermIdentityStatement

/-! # Euler–Poincaré functions on the Lie algebra of an inner form of `GL_n`

For a central simple algebra `B ≅ M_m(D)` of reduced degree `n` over a nonarchimedean local
field `F`, this module states the existence of a Schwartz–Bruhat function on `B` whose value at
`0` is `(-1)^{m-1}` times a constant depending only on `F`, `n` and the additive character, and
whose orbital integral at every integral regular elliptic element is the reciprocal of the
volume of the elliptic torus modulo the centre.
-/

noncomputable section

open MeasureTheory Langlands.CentralSimple Langlands.QuotientIntegration
open Langlands.HarmonicAnalysis.UnitConjugation
open ValuativeRel
open scoped NNReal ENNReal

namespace Langlands.HarmonicAnalysis.EulerPoincare

universe u

attribute [local instance high] BaseChange.leftQuotientMeasurableSpace
attribute [local instance] BaseChange.leftQuotient_borelSpace

local instance subgroupBorelSpace {G : Type*} [Group G] [TopologicalSpace G]
    [MeasurableSpace G] [BorelSpace G] (J : Subgroup G) : BorelSpace J :=
  Subtype.borelSpace (· ∈ J)

/-- The units of a finite field extension `T` of `F` whose norm to `F` has valuation one. These
are the units of the integral closure of `𝒪[F]` in `T`. -/
def normOneUnits (F T : Type u) [Field F] [ValuativeRel F] [Field T] [Algebra F T] :
    Subgroup Tˣ :=
  (Units.map (((ValuativeRel.valuation F).toMonoidWithZeroHom.toMonoidHom).comp
    ((Algebra.norm F : T →* F)))).ker

/-- The volume of `Tˣ / Fˣ` for a Haar measure `μT` on `Tˣ` and the Haar measure on `Fˣ` giving
`𝒪[F]ˣ` volume one: `μT(𝒪_Tˣ) · [Tˣ : Fˣ 𝒪_Tˣ]`. -/
def ellipticTorusCentralVolume (F T : Type u) [Field F] [ValuativeRel F] [Field T] [Algebra F T]
    [TopologicalSpace T] [MeasurableSpace Tˣ] (μT : Measure Tˣ) : ℝ :=
  (μT (normOneUnits F T : Set Tˣ)).toReal *
    (((Units.map (algebraMap F T : F →* T)).range ⊔ normOneUnits F T).index : ℝ)

/-- On every central simple algebra `B ≅ M_m(D)` of reduced degree `n` over `F` there is a
Schwartz–Bruhat function with value `(-1)^{m-1} K` at `0`, where `K ≠ 0` depends only on `F`, `n`
and `ψ`, whose orbital integral at every regular elliptic `s Y` integral over `𝒪[F]` is the
reciprocal of `ellipticTorusCentralVolume`. When `ψ` has conductor `𝒪[F]`,
`K = q^{n(n+1)/2} / (n (q^n - 1))` with `q` the order of the residue field. -/
def LieAlgebraEulerPoincareFunctionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    [CharZero F] (ψ : UnitaryAdditiveCharacter F) (n : ℕ), 0 < n →
    ∃ K : ℂ, K ≠ 0 ∧
      ((∀ x : F, (∀ y ∈ 𝒪[F], ψ (x * y) = 1) ↔ x ∈ 𝒪[F]) →
        K = (Nat.card 𝓀[F] : ℂ) ^ (n * (n + 1) / 2) /
          ((n : ℂ) * ((Nat.card 𝓀[F] : ℂ) ^ n - 1))) ∧
      ∀ (B : Type u) [Ring B] [Algebra F B] [FiniteDimensional F B] [Algebra.IsCentral F B]
        [IsSimpleRing B] [TopologicalSpace B] [IsModuleTopology F B] [LocallyCompactSpace B]
        [T2Space B] [MeasurableSpace B] [BorelSpace B] [MeasurableSpace Bˣ] [BorelSpace Bˣ],
        letI : IsTopologicalRing B := IsModuleTopology.isTopologicalRing F B
        letI : ContinuousSMul F B := IsModuleTopology.toContinuousSMul F B
        letI : NontriviallyNormedField F := LocalGalois.localNormedField F
        ∀ (m : ℕ) (D : Type u) [DivisionRing D] [Algebra F D],
          Nonempty (B ≃ₐ[F] Matrix (Fin m) (Fin m) D) → reducedDegree F B = n →
          ∃ f : SchwartzBruhat B, f 0 = (-1 : ℂ) ^ (m - 1) * K ∧
            ∀ (T : Type u) [Field T] [Algebra F T] [FiniteDimensional F T]
              [TopologicalSpace T] [IsModuleTopology F T] [MeasurableSpace Tˣ] [BorelSpace Tˣ],
              Module.finrank F T = n →
              ∀ (iB : T →ₐ[F] B) (b : T), Algebra.adjoin F ({b} : Set T) = ⊤ →
              ∀ (μT : Measure Tˣ) [μT.IsHaarMeasure],
                let Y := iB b
                let C := conjugationCentralizer Y
                ∀ (μC : Measure C) [μC.IsHaarMeasure] [μC.IsMulRightInvariant]
                  (ν : Measure (LeftQuotient C)),
                  IsCompatible C (reducedTraceUnitHaar F B ψ) μC ν →
                  μC.map Subtype.val = μT.map (Units.map iB.toMonoidHom) →
                  ∀ (hY : OrbitalIntegralConverges Y ν) (s : Fˣ),
                    (∀ i, (minpoly F ((s : F) • b)).coeff i ∈ 𝒪[F]) →
                    orbitalDistribution Y ν hY (scalarDilation s⁻¹ f) *
                      (ellipticTorusCentralVolume F T μT : ℂ) = 1

end Langlands.HarmonicAnalysis.EulerPoincare

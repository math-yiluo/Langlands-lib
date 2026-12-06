import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.LocalField.ResidueNormalization

/-! # Uniqueness of the Whittaker functional on an exceptional representation

Kazhdan and Patterson (Metaplectic forms, §I.3, Corollary I.3.6, p. 79) determine, when the
residue characteristic does not divide `n`, when the exceptional representation `V₀(ω')` of the
`n`-fold cover of `GL_r` with twisting parameter `c` has a unique Whittaker functional up to
scalars: exactly when `r = n - 1` and `2(c + 1) ≡ 0 (mod n)`, or when `r = n`.

As printed, the corollary does not exclude `r = 1`, where it fails: for `GL_1` the space of
Whittaker functionals has dimension `n / gcd(n, 2c)`, which is `1` whenever `n ∣ 2c`, also for
`n ≥ 3`. `KPExceptionalWhittakerUniquenessStatement` is the corollary for the covers of
`GL_{r+1}` with `0 < r`, that is, of rank at least `2`.
-/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

/-- At a fixed cover of `GL_{r+1}` whose cocycle on the torus is the Kazhdan–Patterson pairing
with parameter `c`: for every exceptional inducing datum `P`, every lift `g` of the longest
permutation, every Haar measure `μ` on the lifted radical intersection, every intertwiner `I`
given by the standard integral and every nontrivial additive character `ψ`, the Whittaker
functionals on the image of `I` (the exceptional representation `V₀(ω')`) form a space of
dimension `1` exactly when `r + 1 = n - 1` and `n ∣ 2(c + 1)`, or `r + 1 = n`. -/
def KPExceptionalWhittakerUniqueAtCover
    {F : Type u} [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    {r n : ℕ} (σ : CentralTwoCocycle (GeneralLinear (r + 1) F) (rootsOfUnity n F))
    (H : Fˣ →* Fˣ →* rootsOfUnity n F) (c : ℤ) (hn : (n : F) ≠ 0)
    (hA : ∀ a : rootsOfUnity n F, a ^ n = 1)
    (hσ : ∀ t v : Fin (r + 1) → Fˣ,
      σ (diagonalUnits t, diagonalUnits v) = torusPairing H c t v) : Prop :=
  ∀ (D : LocalSplitData (projection σ)) (ε : FaithfulCoefficientCharacter (rootsOfUnity n F))
    (P : KPPrincipalSeriesCharacter σ D ε),
    IsKPExceptionalCharacter σ H c hA hσ P.centralCharacter →
    ∀ (g : σ.Extension) (hg : projection σ g = GeneralLinear.permutation (r + 1) F Fin.revPerm),
    letI := D.topology
    let U := kpIntertwiningSubgroup σ D hn g
    letI : MeasurableSpace U := kpIntertwiningBorel σ D hn g
    ∀ (μ : Measure U), μ.IsHaarMeasure →
    ∀ I : KPPrincipalSeriesIntertwiner hn P (P.weylTwist hg), HasKPIntertwiningIntegral hn P hg μ I →
    ∀ ψ : UnitaryAdditiveCharacter F,
      (Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) = 1 ↔
        (r + 2 = n ∧ (n : ℤ) ∣ 2 * (c + 1)) ∨ r + 1 = n)

/-- Kazhdan–Patterson, Corollary I.3.6, for the parameter `c` cover of `GL_{r+1}` with `0 < r`
over a nonarchimedean local field containing the `n`-th roots of unity, built from their Hilbert
symbol or its inverse, when the residue characteristic does not divide `n` (`|n| = 1`): an
exceptional representation has a unique Whittaker functional up to scalars exactly when
`r + 1 = n - 1` and `n ∣ 2(c + 1)`, or `r + 1 = n`. -/
def KPExceptionalWhittakerUniquenessStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n], 0 < r →
    ∀ (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (r + 1) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) F))
      (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    LocalField.residueNormalizedAbsoluteValue F (n : F) = 1 →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalWhittakerUniqueAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson

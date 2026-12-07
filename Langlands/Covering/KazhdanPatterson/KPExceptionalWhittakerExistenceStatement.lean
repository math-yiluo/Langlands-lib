import Langlands.Covering.KazhdanPatterson.KPExceptionalWhittakerDimensionStatement

/-! # Whittaker functionals on exceptional representations in every residue characteristic

Kazhdan and Patterson (Metaplectic forms, §II.2, Corollary II.2.6, p. 127) deduce from their
global theory (Theorem II.2.5) and the local Theorem I.3.5 a statement about the exceptional
representations `V₀(ω')` of the `n`-fold cover of `GL_r` with twisting parameter `c` over every
nonarchimedean local field containing the `n`-th roots of unity, without the hypothesis that the
residue characteristic is prime to `n`. Let `N = kpFreeDotOrbitImageCount r n c` be the number of
Theorem I.3.5. Then

* if `N > 0`, the space of Whittaker functionals on `V₀(ω')` is nonzero;
* if `N = 1`, it has dimension `1`.

`KPExceptionalWhittakerExistenceStatement` is this corollary for the covers of `GL_{r+1}`.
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
given by the standard integral and every nontrivial additive character `ψ`, the space of
Whittaker functionals on the image of `I` (the exceptional representation `V₀(ω')`) is nonzero
when `kpFreeDotOrbitImageCount (r + 1) n c` is positive, and has dimension `1` when that number
is `1`. -/
def KPExceptionalWhittakerExistenceAtCover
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
      (0 < kpFreeDotOrbitImageCount (r + 1) n c →
        0 < Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpPrincipalSeriesIntertwinerImage hn I).obj.representation)) ∧
      (kpFreeDotOrbitImageCount (r + 1) n c = 1 →
        Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) = 1)

/-- Kazhdan–Patterson, Corollary II.2.6, for the parameter `c` cover of `GL_{r+1}` over a
nonarchimedean local field containing the `n`-th roots of unity, built from their Hilbert symbol
or its inverse, in every residue characteristic: the space of Whittaker functionals on every
exceptional representation is nonzero when `kpFreeDotOrbitImageCount (r + 1) n c` is positive,
and has dimension `1` when that number is `1`. -/
def KPExceptionalWhittakerExistenceStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
    (H : Fˣ →* Fˣ →* rootsOfUnity n F),
    (H = KTheory.hilbertNormResiduePairing hζ ∨ H = (KTheory.hilbertNormResiduePairing hζ)⁻¹) →
    ∀ (c : ℤ)
      (hc : (typeASteinbergProjection (r + 1) F).ker ≤
        Subgroup.center (TypeASteinbergGroup (r + 1) F))
      (ψ : (typeASteinbergProjection (r + 1) F).ker →* rootsOfUnity n F),
    (∀ α x y, ψ (typeASteinbergDefect α x y) = H⁻¹ x y) →
    let hA (a : rootsOfUnity n F) : a ^ n = 1 :=
      Subtype.ext ((mem_rootsOfUnity n (a : Fˣ)).mp a.property)
    let σ := steinbergKPCocycle hc ψ n hn hA H c
    ∀ hσ, KPExceptionalWhittakerExistenceAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson

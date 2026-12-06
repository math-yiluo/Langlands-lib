import Langlands.Covering.KazhdanPatterson.KPExceptionalImageStatement
import Langlands.LocalField.ResidueNormalization

/-! # The dimension of the Whittaker functionals on an exceptional representation

Kazhdan and Patterson (Metaplectic forms, §I.3, Theorem I.3.5, p. 79) compute, when the residue
characteristic does not divide `n`, the dimension of the space of Whittaker functionals on the
exceptional representation `V₀(ω')` of the `n`-fold cover of `GL_r` with twisting parameter `c`.
The answer is a count of orbits of the symmetric group: `S_r` acts on `ℤ^r` by the dot action
`w[m] = w(m - ρ) + ρ`, with `ρ = (1, 2, …, r)` and `w(m) = (m_{w⁻¹(1)}, …, m_{w⁻¹(r)})` (p. 78);
the lattice `Λ = {f ∈ ℤ^r : f_j ≡ (2c+1) ∑_k f_k (mod n) for all j}` (p. 77) contains `nℤ^r`;
and the dimension is the number of images in `ℤ^r/Λ` of the free orbits (orbits of size `r!`) of
`S_r` on `ℤ^r/nℤ^r`.

`kpFreeDotOrbitImageCount r n c` is that number: the number of classes of the vectors `m ∈ ℤ^r`
whose orbit modulo `n` is free, two such vectors `x`, `y` being identified when `y - w[x] ∈ Λ`
for some `w`. `KPExceptionalWhittakerDimensionStatement` asserts Theorem I.3.5 for the covers of
`GL_{r+1}` of Kazhdan and Patterson, for every exceptional genuine principal series, every Haar
measure, every intertwiner given by the longest-element integral and every nontrivial additive
character.
-/

noncomputable section

open MeasureTheory

namespace Langlands.KazhdanPatterson

open GeneralLinear.Iwasawa (diagonalUnits)
open NormalizedTwoCocycle.Extension (projection)
open HarmonicAnalysis (UnitaryAdditiveCharacter)

attribute [local instance] trivialCoefficientAction

universe u

section Combinatorics

/-- The vector `ρ = (1, 2, …, r)` of Kazhdan–Patterson, p. 78, indexed by `Fin r`. -/
def kpWhittakerRho (r : ℕ) : Fin r → ℤ := fun i => (i : ℤ) + 1

/-- The dot action `w[m] = w(m - ρ) + ρ` of Kazhdan–Patterson, p. 78, where `w` permutes the
coordinates by `w(m)_i = m_{w⁻¹(i)}`. -/
def kpDotAction {r : ℕ} (w : Equiv.Perm (Fin r)) (m : Fin r → ℤ) : Fin r → ℤ :=
  fun i => (m (w.symm i) - kpWhittakerRho r (w.symm i)) + kpWhittakerRho r i

/-- The orbit of the class of `m` in `ℤ^r/nℤ^r` under the dot action is free (has `r!`
elements): only the identity fixes `m` modulo `n`. -/
def IsKPFreeDotOrbit (n : ℕ) {r : ℕ} (m : Fin r → ℤ) : Prop :=
  ∀ w : Equiv.Perm (Fin r), (∀ i, (n : ℤ) ∣ kpDotAction w m i - m i) → w = 1

/-- Membership in the lattice `Λ = {f ∈ ℤ^r : f_j ≡ (2c+1) ∑_k f_k (mod n)}` of
Kazhdan–Patterson, p. 77. -/
def IsKPWhittakerLatticeVector (n : ℕ) (c : ℤ) {r : ℕ} (f : Fin r → ℤ) : Prop :=
  ∀ j, (n : ℤ) ∣ f j - (2 * c + 1) * ∑ k, f k

/-- Two vectors with free orbits modulo `n` are related when the image of the orbit of the first
in `ℤ^r/Λ` contains the class of the second: `y - w[x] ∈ Λ` for some permutation `w`. -/
def KPDotOrbitImageRel (n : ℕ) (c : ℤ) {r : ℕ}
    (x y : {m : Fin r → ℤ // IsKPFreeDotOrbit n m}) : Prop :=
  ∃ w : Equiv.Perm (Fin r), IsKPWhittakerLatticeVector n c (y.val - kpDotAction w x.val)

/-- The number `N` of Theorem I.3.5 of Kazhdan–Patterson: the number of images in `ℤ^r/Λ` of the
free orbits of the dot action of `S_r` on `ℤ^r/nℤ^r`, as the number of classes of
`KPDotOrbitImageRel`. -/
def kpFreeDotOrbitImageCount (r n : ℕ) (c : ℤ) : ℕ :=
  Nat.card (Quot (KPDotOrbitImageRel (r := r) n c))

end Combinatorics

/-- At a fixed cover of `GL_{r+1}` whose cocycle on the torus is the Kazhdan–Patterson pairing
with parameter `c`: for every exceptional inducing datum `P`, every lift `g` of the longest
permutation, every Haar measure `μ` on the lifted radical intersection and every intertwiner `I`
given by the standard integral, the Whittaker functionals on the image of `I` (the exceptional
representation `V₀(ω')`) form a space of dimension `kpFreeDotOrbitImageCount (r + 1) n c`, for
every nontrivial additive character `ψ`. -/
def KPExceptionalWhittakerDimensionAtCover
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
      Module.rank ℂ (kpWhittakerFunctionals σ D hn ψ
          (kpPrincipalSeriesIntertwinerImage hn I).obj.representation) =
        kpFreeDotOrbitImageCount (r + 1) n c

/-- Kazhdan–Patterson, Theorem I.3.5, for the parameter `c` cover of `GL_{r+1}` over a
nonarchimedean local field containing the `n`-th roots of unity, built from their Hilbert symbol
or its inverse, when the residue characteristic does not divide `n` (`|n| = 1`): the space of
Whittaker functionals on every exceptional representation has dimension
`kpFreeDotOrbitImageCount (r + 1) n c`. -/
def KPExceptionalWhittakerDimensionStatement : Prop :=
  ∀ (F : Type u) [Field F] [ValuativeRel F] [TopologicalSpace F] [IsNonarchimedeanLocalField F]
    (r n : ℕ) [NeZero n] (hζ : (primitiveRoots n F).Nonempty) (hn : (n : F) ≠ 0)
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
    ∀ hσ, KPExceptionalWhittakerDimensionAtCover σ H c hn hA hσ

end Langlands.KazhdanPatterson

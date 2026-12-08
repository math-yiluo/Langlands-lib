import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.GenuineBorelConstantTerm

/-!
# Factorization of the long intertwining integral near an exceptional point

Let `ω` be an exceptional quasicharacter for the number field cover of `GL_r(𝔸_K)` built from the
Hilbert symbol of Kazhdan and Patterson. For a pure tensor `f_* = ⊗_v f_{*,v}` in the second
realization `𝓕_*` (*Metaplectic forms*, §II.1, pp. 109–110), the long intertwining integral
factors, in its range of absolute convergence, as the tensor product of the local intertwining
integrals (Proposition II.1.2). At the places outside a finite set `S` the local integral of the
spherical vector is `∏_{α>0} L_v(z_α) / L_v(1 + z_α)` times the spherical vector, with
`z_α = n(νᵢ - νⱼ)` for `α = (i, j)` and `L_v` the local L-factors of the root characters
(Proposition I.2.4). The sections `𝓕₀(ω)` form the first realization. The isomorphism
`𝓕_* → 𝓕₀` of p. 109 sums a section over rational diagonal translates,
`f₀(g) = ∑_{h ∈ H*_{n,k} Z*_k \ H*_k} f_*(h g)`, and carries the intertwining integral of `𝓕_*`
to that of `𝓕₀`. Since `ω_*` is chosen equal to `ω₀` on `(H*_k H̃_{n,𝔸} Z̃_𝔸) ∩ H̃_{*,𝔸}`
(pp. 108–109), the summand is constant on the cosets of `H*_k ∩ H̃_{*,𝔸}`, whose index over
`H*_{n,k} Z*_k` is finite. So the sum is that finite index times the sum over
`(H*_k ∩ H̃_{*,𝔸}) \ H*_k`. On the target of `I_{w₀}` the same holds with `H̃_{*,𝔸}` replaced by
its `w₀`-conjugate, which agrees with `H̃_{*,v}` at the places where `H̃_{*,v}` is canonical.
Hence

`(∏_{α>0} Λ_α(1 + z_α)) · I_{w₀}(f₀, ν)(g) = (∏_{α>0} Λ_α(z_α)) · ‖t‖^{w₀ν} · E(ν)`,

where `Λ_α` is the completed L-function of the root character `α`, `t` is the Iwasawa diagonal
of `g`, and `‖t‖^{w₀ν} E(ν)` is the value at `g` of the transport to the
first realization of the tensor `⊗_v ∏_{α>0} (L_v(1 + z_α) / L_v(z_α)) · I_{w₀,v} f_{*,v}`. For
fixed `g` only finitely many classes `h` contribute, the same for every `ν`, because the spherical
vectors are supported on `N_v H̃_{*,v} K_v` (Lemma I.1.3). The local integrals at the places of `S`
converge on the convex open set of the `ν` with `(j - i) + n Re(νᵢ - νⱼ) > 0` for all `i < j`,
which contains `0` and points of the range of absolute convergence of `I_{w₀}`, and are
holomorphic there. For suitable `f_{*,v}` the tensor does not vanish at `ν = 0`; its transport is
then nonzero, and a point `g` where it does not vanish gives `E(0) ≠ 0`.

`KPExceptionalLongIntertwinerFactorizationProperties` formulates this for a cover given by
restricted-product cocycle data with coefficients killed by `n`: there are a section `f ∈ 𝓕₀(ω)`,
a point `g` and a function `E` holomorphic on a connected open set `Ω` containing `0` and points of
the range of absolute convergence, with `E(0) ≠ 0`, such that the identity above holds at the points
of `Ω` in that range. `KPExceptionalLongIntertwinerFactorizationStatement` asserts it for the
Kazhdan–Patterson cover built from their Hilbert symbol. The statement is not proved here.
-/

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)
open scoped Manifold

attribute [local instance] trivialCoefficientAction

universe u w

section Properties

variable {K : Type u} [Field K] [NumberField K] {n : ℕ} [NeZero n]
  {r : ℕ} {A : Type w} [CommGroup A]
  (D : RestrictedProductCocycleData (adelicTameLinearLevel (kpNumberFieldIntegralRings (K := K))
    (kpNumberFieldTamePlaces (K := K) n) r) A) (c : ℤ)
  [∀ v, TopologicalSpace (D.localCocycle v).Extension]
  [∀ v, IsTopologicalGroup (D.localCocycle v).Extension]
  (hOpen : ∀ᶠ v in cofinite, IsOpen (D.liftedLevel v : Set (D.localCocycle v).Extension))
  (hπ : ∀ v, IsLocalHomeomorph (projection (D.localCocycle v)))
  (hA : ∀ a : A, a ^ n = 1) (σ : RationalGL K r →* D.cocycle.Extension)
  (hσ : ∀ γ, kpNumberFieldAdelicProjection D (σ γ) = AdelicGL.rational K r γ)
  (ε : A →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K)))

/-- Factorization of the long intertwining integral near an exceptional point, on the cover given
by `D`, with the lift `σ` of the rational points and the measure `μ` on `𝔸_K`. For every exceptional
quasicharacter `ω` of `kpPowerCenterPreimage D c` extending `ε`, with real exponent `λ`, let `χ i j`
(`i < j`) be its root characters and `Λ i j` their completed L-functions. Then there are a section
`f ∈ 𝓕₀(ω)` with a flat family `F` through it, a point `g` with the diagonal `t` of an Iwasawa
factorization of its image, a preconnected open set `Ω ∋ 0` containing a point `ν` with
`λ + Re ν - ρ` in the open dominant Weyl chamber, and a function `E` complex differentiable on `Ω`
with `E 0 ≠ 0`, such that at every `ν ∈ Ω` with `λ + Re ν - ρ` in the open dominant chamber, and
at which every `Λ i j` is analytic at `n(νᵢ - νⱼ)` and at `1 + n(νᵢ - νⱼ)`,

`(∏_{i<j} Λ i j (1 + n(νᵢ - νⱼ))) · I_{w₀} (F ν) g = ‖t‖^{w₀ν} · (∏_{i<j} Λ i j (n(νᵢ - νⱼ))) · E ν`

for the longest permutation `w₀ = Fin.revPerm`, where `(w₀ν)ᵢ = ν (w₀ i)`. -/
def KPExceptionalLongIntertwinerFactorizationProperties : Prop :=
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∃ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
      IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F ∧
    ∃ (g : D.cocycle.Extension) (t : Fin r → Ideles K),
      IsBorelIwasawaDiagonal (kpNumberFieldAdelicProjection D g) t ∧
    ∃ (Ω : Set (Fin r → ℂ)) (E : (Fin r → ℂ) → ℂ),
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin r → ℂ) ∈ Ω ∧
      (∃ ν ∈ Ω, IsKPEisensteinDominant (fun i => l i + (ν i).re)) ∧
      DifferentiableOn ℂ E Ω ∧ E 0 ≠ 0 ∧
      ∀ ν ∈ Ω, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        (∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2))) →
        letI := D.adelicTopology
        (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
          borelIntertwiningIntegral (kpNumberFieldUnipotentLiftFamily D hOpen hπ σ hA hσ) μ
            Fin.revPerm (F ν) g =
        borelHeightCharacter (fun i => ν (Fin.rev i)) t *
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * E ν

end Properties

/-- Factorization of the long intertwining integral of Kazhdan and Patterson near the exceptional
points (§II.1, pp. 110–114), for the number field cover of `GL_r(𝔸_K)` built from the Hilbert
symbol of Kazhdan and Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with
parameter `c`, and its rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for
every injective character `ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μ` on `𝔸_K` with
`meas(𝔸_K / K) = 1`, the cover satisfies `KPExceptionalLongIntertwinerFactorizationProperties`. -/
def KPExceptionalLongIntertwinerFactorizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (r : ℕ) (c : ℤ)
    (hc : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker ≤
        Subgroup.center (TypeASteinbergGroup r (placeCompletion K v)))
    (ρ : ∀ v : KTheory.NumberFieldPlace K,
      (typeASteinbergProjection r (placeCompletion K v)).ker →* rootsOfUnity n K)
    (J : ∀ v : KTheory.NumberFieldPlace K,
      Subgroup (Matrix.SpecialLinearGroup (Fin (r + 1)) (placeCompletion K v)))
    (hJ : ∀ v ∈ kpNumberFieldTamePlaces (K := K) n,
      J v = integralSpecialLinear (r + 1) (kpNumberFieldIntegralRings v))
    (s : ∀ v : KTheory.NumberFieldPlace K,
      J v →* (steinbergPushoutCocycle (hc v) (ρ v)).Extension)
    (hs : ∀ v (x : J v), (s v x).right = x.val)
    (hcoeff : ∀ v : KTheory.NumberFieldPlace K, ∀ (α : TypeARoot (r + 1))
      (a b : (placeCompletion K v)ˣ),
      ρ v (typeASteinbergDefect α a b) =
        (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ v a b)⁻¹)
    (hTor : Function.Injective (typeATorusQuotientProjection r K))
    [∀ v, TopologicalSpace
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    [∀ v, IsTopologicalGroup
      ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v).Extension]
    (hOpen : ∀ᶠ v in cofinite,
      IsOpen ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).liftedLevel v :
        Set ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
          v).Extension))
    (hπ : ∀ v, IsLocalHomeomorph
      (projection ((WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs).localCocycle
        v)))
    (ε : rootsOfUnity n K →* ℂˣ) (μ : @Measure (Adeles K) (borel (Adeles K))),
    Function.Injective ε → IsCovolumeOneAdeleHaar μ →
    KPExceptionalLongIntertwinerFactorizationProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson

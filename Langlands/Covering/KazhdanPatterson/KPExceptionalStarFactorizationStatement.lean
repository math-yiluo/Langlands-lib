import Langlands.Covering.KazhdanPatterson.KPStarInverseTransferStatement
import Langlands.Covering.KazhdanPatterson.KPExceptionalResidueStatement
import Langlands.Covering.KazhdanPatterson.KPIntertwiningInducedLaw

/-!
# Factorization of the long intertwining integral near an exceptional point, second realization

Let `ω` be an exceptional quasicharacter for the number field cover of `GL_r(𝔸_K)` built from the
Hilbert symbol of Kazhdan and Patterson, `w₀` the longest permutation and `ω₁ = ʷ⁰ω` the conjugate
character. Kazhdan and Patterson (*Metaplectic forms*, §II.1, Proposition II.1.2, p. 110) factor
the long intertwining integral `I_{w₀}` in the second realization `𝓕_*` of the sections: on a pure
tensor, a restricted tensor product of local vectors, and in its range of absolute convergence,
`I_{w₀}` acts as the tensor product of the local intertwining integrals. At the places `v` outside
a finite set `S` the local integral sends the normalized spherical vector to
`∏_{α>0} L_v(z_α) / L_v(1 + z_α)` times the normalized spherical vector (Proposition I.2.4), with
`z_α = n(νᵢ - νⱼ)` for `α = (i, j)`. At the places of `S` the local integrals, multiplied by
`∏_{α>0} L_v(1 + z_α) / L_v(z_α)`, are holomorphic near `ν = 0` (Proposition I.2.3; I.6.1 and
Theorem I.6.4 at the archimedean places), and the local sections can be chosen so that they do not
vanish at `ν = 0`.

The second realization of `𝓕₀(ω₁)` through a restricted product `H̃_{*,𝔸}` of local maximal abelian
subgroups is the image of the average `Φ = kpSectionAverage` (p. 109). Applied to the
height-normalized intertwining integral `kpNormalizedIntertwining w₀ (F ν) ν` of the flat family
`F` through a section `f ∈ 𝓕₀(ω)`, the average gives the second-realization intertwining integral
of the second-realization family of `f`, normalized by the same height (the compatibility of `Φ`
with the intertwining integrals stated in `KPFactorizableSectionsProperties`). The factorization
therefore says that this average equals `(∏_{α>0} Λ_α(z_α) / Λ_α(1 + z_α)) · E(x, ν)` for a
function `E` holomorphic in `ν` near `0`: up to a nonzero constant and the height, the restricted
tensor product of the normalized local integrals applied to a pure tensor. The completed
L-functions `Λ_α` differ from the products of the local factors by the same power of `π` at both
arguments, which cancels in the ratio.

`KPExceptionalStarFactorizationProperties` formulates this for a cover given by restricted-product
cocycle data with coefficients killed by `n`, and `KPExceptionalStarFactorizationStatement` asserts
it for the Kazhdan–Patterson cover. Besides the identity, `E` satisfies the left transformation law
of `𝓕_*` on `H̃_{*,𝔸}`; for every `x` only finitely many classes of rational diagonal matrices
modulo `H_{*,k}` translate `x` to a point where `E` is not identically zero on the open set (the
supports of the normalized spherical vectors, Lemma I.1.3, pp. 59–60); and `E(x, 0) ≠ 0` at some
point `x`. The statement is not proved here.
-/

noncomputable section

set_option autoImplicit false

namespace Langlands.KazhdanPatterson

open Filter MeasureTheory Langlands.Global Langlands.Covering.GenuineAutomorphic
open Langlands.GeneralLinear NumberField Langlands.Analysis.Meromorphic
open KTheory GlobalClassFieldTheory.Reciprocity
open NormalizedTwoCocycle.Extension (projection)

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

/-- Factorization of the long intertwining integral near an exceptional point in the second
realization, on the cover given by `D`, with the lift `σ` of the rational points and the measure
`μ` on `𝔸_K`. Let `ω` be an exceptional quasicharacter of `kpPowerCenterPreimage D c` extending
`ε`, with real exponent `λ`, root characters `χ i j` (`i < j`) and their completed L-functions
`Λ i j`. Then there are

* a section `f ∈ 𝓕₀(ω)` with a flat family `F` through it;
* the conjugate `ω₁` of `ω` by `σ(P_{w₀})`, `w₀ = Fin.revPerm`, satisfying
  `IsKPEisensteinCharacter`;
* a family `H` of local maximal abelian subgroups as in `IsKPLocalMaximalAbelianFamily`, whose
  restricted product `H̃_{*,𝔸}` contains `H̃_{n,𝔸} Z̃_𝔸` and lies in `H̃_𝔸`, a quasicharacter `ω'`
  of `H̃_{*,𝔸}` as in `IsKPStarCharacter` for `ω₁`, and an `H̃_{*,𝔸}`-invariant probability measure
  `μ'` on `kpStarQuotient D c σ H`;
* a preconnected open set `Ω ∋ 0` containing a point `ν` of the global convergence chamber
  (`IsKPEisensteinDominant (λ + Re ν)`: `λ + Re ν - ρ` lies in the open dominant chamber, `ρ` the
  half sum of the positive roots, that is, consecutive coordinates of `λ + Re ν` differ by more
  than `1`), and a function `E` on the cover times `ℂʳ`,

such that

* for every `x`, `ν ↦ E x ν` is complex differentiable on `Ω`;
* for every `ν ∈ Ω`, `E (h x) ν = ω'(h) δ_B^{1/2}(h) E x ν` for `h ∈ H̃_{*,𝔸}`;
* for every `x`, only finitely many classes `q` of rational diagonal matrices modulo
  `H_{*,k} = kpRationalStarTorus D σ H` (represented by `Quotient.out q`) have
  `E (σ(q) x) ν ≠ 0` for some `ν ∈ Ω`;
* `E x 0 ≠ 0` for some `x`;
* at every `ν ∈ Ω` in the global convergence chamber, the height-normalized
  intertwining integral `M_ν = kpNormalizedIntertwining w₀ (F ν) ν` lies in `𝓕₀(ω₁)`, and if
  moreover every `Λ i j` is analytic at `n(νᵢ - νⱼ)` and at `1 + n(νᵢ - νⱼ)`, then for every `x`

  `(∏_{i<j} Λ i j (1 + n(νᵢ - νⱼ))) · Φ M_ν (x) = (∏_{i<j} Λ i j (n(νᵢ - νⱼ))) · E x ν`,

  where `Φ M_ν (x) = ∫ (ω'(h) δ_B^{1/2}(h))⁻¹ M_ν(h x) dμ'` is `kpSectionAverage`. -/
def KPExceptionalStarFactorizationProperties : Prop :=
  letI := D.adelicTopology
  ∀ (ω : kpPowerCenterPreimage D c →* ℂˣ) (l : Fin r → ℝ),
    IsKPEisensteinCharacter D c σ ε ω → IsKPEisensteinExponent D c ω l →
    IsKPAdelicExceptionalCharacter D c ω →
    ∀ χ : Fin r → Fin r → HeckeCharacter K,
      (∀ i j : Fin r, i < j → IsKPRootPowerHeckeCharacter D c ω i j (χ i j)) →
    ∀ Λ : Fin r → Fin r → ℂ → ℂ, (∀ i j : Fin r, i < j → (χ i j).IsCompletedLFunction (Λ i j)) →
    ∃ f ∈ kpEisensteinSections D c σ hOpen hπ hA hσ ω,
    ∃ F : (Fin r → ℂ) → D.cocycle.Extension → ℂ,
      IsFlatBorelFamily (kpNumberFieldAdelicProjection D) f F ∧
    ∃ ω₁ : kpPowerCenterPreimage D c →* ℂˣ,
      IsConjugateCharacter (σ (GroupScheme.GeneralLinear.permGL K Fin.revPerm)) ω ω₁ ∧
      IsKPEisensteinCharacter D c σ ε ω₁ ∧
    ∃ (H : ∀ v, Subgroup (D.localCocycle v).Extension), IsKPLocalMaximalAbelianFamily D H ∧
    ∃ (hc : kpPowerCenterPreimage D c ≤ kpAdelicLocalProduct D H)
      (hT : kpAdelicLocalProduct D H ≤ kpAdelicTorusPreimage D)
      (ω' : kpAdelicLocalProduct D H →* ℂˣ),
      IsKPStarCharacter D c σ (kpAdelicLocalProduct D H) hc ω₁ ω' ∧
    letI : MeasurableSpace (kpStarQuotient D c σ H) := borel _
    ∃ μ' : Measure (kpStarQuotient D c σ H), IsProbabilityMeasure μ' ∧
      SMulInvariantMeasure (kpAdelicLocalProduct D H) (kpStarQuotient D c σ H) μ' ∧
    ∃ (Ω : Set (Fin r → ℂ)) (E : D.cocycle.Extension → (Fin r → ℂ) → ℂ),
      IsOpen Ω ∧ IsPreconnected Ω ∧ (0 : Fin r → ℂ) ∈ Ω ∧
      (∃ ν ∈ Ω, IsKPEisensteinDominant (fun i => l i + (ν i).re)) ∧
      (∀ x, DifferentiableOn ℂ (E x) Ω) ∧
      (∀ ν ∈ Ω, ∀ (h : kpAdelicLocalProduct D H) (x : D.cocycle.Extension),
        E ((h : D.cocycle.Extension) * x) ν =
          (ω' h : ℂ) * (borelHalfModulus (kpNumberFieldAdelicProjection D)
            ⟨h, hT.trans (kpAdelicTorusPreimage_le_borelPreimage D) h.2⟩ : ℂ) * E x ν) ∧
      (∀ x : D.cocycle.Extension,
        {q : (Fin r → Kˣ) ⧸ kpRationalStarTorus D σ H | ∃ ν ∈ Ω,
          E (σ (GroupScheme.GeneralLinear.diagonalMatrixUnits K (Quotient.out q)) * x) ν ≠
            0}.Finite) ∧
      (∃ x : D.cocycle.Extension, E x 0 ≠ 0) ∧
      ∀ ν ∈ Ω, IsKPEisensteinDominant (fun i => l i + (ν i).re) →
        kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm (F ν) ν ∈
          kpEisensteinSections D c σ hOpen hπ hA hσ ω₁ ∧
        ((∀ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
          AnalyticAt ℂ (Λ p.1 p.2) (n * (ν p.1 - ν p.2)) ∧
            AnalyticAt ℂ (Λ p.1 p.2) (1 + n * (ν p.1 - ν p.2))) →
        ∀ x : D.cocycle.Extension,
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
              Λ p.1 p.2 (1 + n * (ν p.1 - ν p.2))) *
            kpSectionAverage (kpNumberFieldAdelicProjection D) (kpAdelicLocalProduct D H)
              (kpRationalPowerCenterSubgroup D c σ)
              (hT.trans (kpAdelicTorusPreimage_le_borelPreimage D)) ω' μ'
              (kpNormalizedIntertwining D hOpen hπ hA σ hσ μ Fin.revPerm (F ν) ν) x =
          (∏ p ∈ Finset.univ.filter (fun p : Fin r × Fin r => p.1 < p.2),
            Λ p.1 p.2 (n * (ν p.1 - ν p.2))) * E x ν)

end Properties

/-- Factorization of the long intertwining integral of Kazhdan and Patterson near the exceptional
points in the second realization (§II.1, Proposition II.1.2, p. 110; Propositions I.2.3 and I.2.4,
pp. 62–63), for the number field cover of `GL_r(𝔸_K)` built from the Hilbert symbol of Kazhdan and
Patterson (`WeilHilbertSymbol.kpNumberFieldAdelicCocycleData`), with parameter `c`, and its
rational splitting `WeilHilbertSymbol.kpNumberFieldAdelicRationalLift`: for every injective
character `ε : μ_n(K) →* ℂˣ` and every additive Haar measure `μ` on `𝔸_K` with
`meas(𝔸_K / K) = 1`, the cover satisfies `KPExceptionalStarFactorizationProperties`. -/
def KPExceptionalStarFactorizationStatement : Prop :=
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
    KPExceptionalStarFactorizationProperties
      (WeilHilbertSymbol.kpNumberFieldAdelicCocycleData hζ c hc ρ hJ s hs) c hOpen hπ
      (fun a => Subtype.ext ((mem_rootsOfUnity n (a : Kˣ)).mp a.property))
      (WeilHilbertSymbol.kpNumberFieldAdelicRationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      (WeilHilbertSymbol.kpNumberFieldAdelicProjection_rationalLift hζ c hc ρ hJ s hs hcoeff hTor)
      ε μ

end Langlands.KazhdanPatterson

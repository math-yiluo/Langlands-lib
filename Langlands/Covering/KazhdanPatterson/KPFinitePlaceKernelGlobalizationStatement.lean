import Langlands.Covering.KazhdanPatterson.KPFinitePlaceLocalCover

/-! # Globalizing the kernel homomorphism of the local Kazhdan–Patterson cover at a finite place

The number field covers `WeilHilbertSymbol.kpNumberFieldAdelicCocycleData` are built from a family
of homomorphisms `ρ w` on the kernels of the type A Steinberg projections at the places `w` of `K`,
with values in `μ_n(K)`, that send every torus defect to the inverse of the place pairing of the
Kazhdan–Patterson references (the hypothesis `hcoeff` of the statements of §II). At a finite place
`v` the local cover `WeilHilbertSymbol.kpFinitePlaceLocalCocycle` uses only the homomorphism at `v`,
carried to `μ_n(K_v)` (`kpFinitePlaceKernelCharacter`). `KPFinitePlaceKernelGlobalizationStatement`
asserts that every homomorphism on the kernel at `v` with values in `μ_n(K_v)` and the prescribed
torus defects arises in this way from such a family. The statement is not proved here.
-/

noncomputable section

namespace Langlands.KazhdanPatterson

open IsDedekindDomain NumberField KTheory

universe u

/-- Let `K` be a number field containing a primitive `n`-th root of unity, `v` a finite place of
`K` and `ψ` a homomorphism from the kernel of the type A Steinberg projection over the completion
`K_v` (in rank `r + 2`) to `μ_n(K_v)` that sends every torus defect `d_α(a, b)` to the inverse of
`WeilHilbertSymbol.kpFinitePlaceHilbertPairing` at `(a, b)`. Then there is a family `ρ` of
homomorphisms from the kernels at all places `w` of `K` to `μ_n(K)`, each sending every torus
defect `d_α(a, b)` to the inverse of `WeilHilbertSymbol.kpNumberFieldPlacePairing` at `w`, whose
member at `v`, carried to `μ_n(K_v)` by the completion embedding, is `ψ`. -/
def KPFinitePlaceKernelGlobalizationStatement : Prop :=
  ∀ (K : Type u) [Field K] [NumberField K] (n : ℕ) [NeZero n]
    (hζ : (primitiveRoots n K).Nonempty) (v : HeightOneSpectrum (𝓞 K)) (r : ℕ)
    (ψ : (typeASteinbergProjection (r + 1 + 1) (HeightOneSpectrum.adicAbv K v).Completion).ker →*
      rootsOfUnity n (HeightOneSpectrum.adicAbv K v).Completion),
    (∀ (α : TypeARoot (r + 1 + 1 + 1)) (a b : (HeightOneSpectrum.adicAbv K v).Completionˣ),
      ψ (typeASteinbergDefect α a b) = (WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)⁻¹ a b) →
    ∃ ρ : ∀ w : KTheory.NumberFieldPlace K,
        (typeASteinbergProjection (r + 1 + 1) (placeCompletion K w)).ker →* rootsOfUnity n K,
      (∀ (w : KTheory.NumberFieldPlace K) (α : TypeARoot (r + 1 + 1 + 1))
        (a b : (placeCompletion K w)ˣ),
        ρ w (typeASteinbergDefect α a b) =
          (WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹) ∧
      kpFinitePlaceKernelCharacter hζ v ρ = ψ

end Langlands.KazhdanPatterson

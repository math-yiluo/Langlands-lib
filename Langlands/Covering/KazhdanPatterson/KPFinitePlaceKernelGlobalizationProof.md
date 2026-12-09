# Proof of the globalization of a kernel homomorphism at a finite place

The theorem `Langlands.KazhdanPatterson.kpFinitePlaceKernelGlobalization` proves
`Langlands.KazhdanPatterson.KPFinitePlaceKernelGlobalizationStatement`. Let \(K\) be a number
field containing a primitive \(n\)-th root of unity, with \(n > 0\), let \(v\) be a finite place
with completion \(K_v\), and let \(r \in \mathbb N\). Let
`ψ : ker (typeASteinbergProjection (r + 1 + 1) K_v) →* rootsOfUnity n K_v` send every torus
defect `typeASteinbergDefect α a b` to `(WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v)⁻¹ a b`.
Then there is a family `ρ` of homomorphisms
`ρ w : ker (typeASteinbergProjection (r + 1 + 1) (placeCompletion K w)) →* rootsOfUnity n K`,
one for each place `w`, such that every `ρ w` sends `typeASteinbergDefect α a b` to
`(WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹`, and
`kpFinitePlaceKernelCharacter hζ v ρ = ψ`.

## Two auxiliary results

The module proves two results over an arbitrary field \(F\), in rank \(r + 2\), that is for
the Steinberg group of `typeASteinbergData (r + 2)` and its projection onto
\(\mathrm{SL}_{r+3}(F)\).

- `typeASteinbergDefect_val_eq_d`: for every root \(\alpha\) and units \(a, b\), the torus defect
  `typeASteinbergDefect α a b` equals, as an element of the Steinberg group, the defect
  `TypeAKernel.d F r a b` at the first simple root. This combines `TypeAFamily.defect_of_ne`,
  which identifies the defect word of the root datum with the defect of the generator family,
  and `TypeAKernel.defect_eq_d`, which shows that the defects at all roots coincide.
- `exists_typeASteinbergKernelHom`: if \(F\) is infinite and `S : SteinbergSymbol F A` is a
  Steinberg symbol with values in a commutative group \(A\), there is a homomorphism
  \(\theta\) from the kernel of `typeASteinbergProjection (r + 1 + 1) F` to \(A\) with
  \(\theta(\)`typeASteinbergDefect α a b`\() = S(a, b)\) for every root \(\alpha\) and units
  \(a, b\). By Matsumoto's theorem `kpMilnorKernel` (the statement `KPMilnorKernelStatement`),
  there is a multiplicative equivalence \(e\) from `MilnorK2 F` onto the kernel that sends each
  symbol \(\{a, b\}\) to the torus defect at the first simple root. By the first result,
  \(e\{a, b\}\) is then the torus defect at every root. The homomorphism is
  \(\theta = \) `MilnorK2.lift S` \(\circ\, e^{-1}\), and `MilnorK2.lift_symbol` gives
  \(\theta(e\{a, b\}) = S(a, b)\).

## The proof

1. *A homomorphism at every place.* For each place \(w\), the completion \(K_w\) =
   `placeCompletion K w` has characteristic zero, because the algebra map \(K \to K_w\) is
   injective (`charZero_of_injective_algebraMap`); so it is infinite. The Hilbert symbol
   `placeSteinbergSymbol hζ w` is a Steinberg symbol on \(K_w\) with values in
   `rootsOfUnity n K`, and `exists_typeASteinbergKernelHom` gives a homomorphism
   \(\rho_0(w)\) on the kernel at \(w\) sending each torus defect `typeASteinbergDefect α a b` to
   `placeSteinbergSymbol hζ w a b`. Since `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w` is
   by definition the inverse `(placeSteinbergSymbol hζ w).toPairing⁻¹`, this value is
   `(WeilHilbertSymbol.kpNumberFieldPlacePairing hζ w a b)⁻¹`. The family \(\rho_0\) is chosen
   with `choose`.
2. *Replacing the member at \(v\).* Let \(\rho_v\) be `ψ` followed by the inverse of
   `kpFinitePlaceCoefficientEquiv hζ v`, the identification of \(\mu_n(K)\) with
   \(\mu_n(K_v)\). The family is `ρ = Function.update ρ₀ (.inl v) ρ_v`.
3. *The defects.* At a place \(w \ne v\), `ρ w = ρ₀ w`, and step 1 applies. At \(w = v\),
   the completion `placeCompletion K (.inl v)` is by definition
   `(HeightOneSpectrum.adicAbv K v).Completion`, and the hypothesis on `ψ` gives
   \(\rho_v(\)`typeASteinbergDefect α a b`\()\) as the image under the inverse identification of
   `(WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v a b)⁻¹`. The lemma
   `WeilHilbertSymbol.kpNumberFieldPlacePairing_finite` writes
   `WeilHilbertSymbol.kpFinitePlaceHilbertPairing hζ v a b` as the image of
   `WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a b` under
   `kpFinitePlaceCoefficientEquiv hζ v`. Since the identification is multiplicative, the value is
   `(WeilHilbertSymbol.kpNumberFieldPlacePairing hζ (.inl v) a b)⁻¹`.
4. *The member at \(v\).* `kpFinitePlaceKernelCharacter hζ v ρ` is `ρ (.inl v) = ρ_v` followed
   by `kpFinitePlaceCoefficientEquiv hζ v`, which is `ψ` (`MulEquiv.apply_symm_apply`, checked
   pointwise with `MonoidHom.ext`).

The proof does not use the hypothesis on `ψ` to determine `ψ`: the member at \(v\) is `ψ`
itself, carried to \(\mu_n(K)\), and the hypothesis only supplies its torus defects. The
statement's Markdown describes another argument, which compares `ψ` with the homomorphism built
from the Hilbert symbol at \(v\) through their common values on the generating defects; the Lean
proof does not need that comparison.

## Sources

The step made explicit is the one that D. A. Kazhdan and S. J. Patterson, *Metaplectic forms*,
Publ. Math. IHÉS 59 (1984), §0.2, p. 49 (PDF p. 16), and the proof of Corollary II.2.6,
p. 127, take for granted when they regard a local cover at \(v\) as the local factor of the
global cover built from the Hilbert symbols.
[DOI 10.1007/BF02698770](https://doi.org/10.1007/BF02698770)

Matsumoto's theorem enters through `kpMilnorKernel`: H. Matsumoto, *Sur les sous-groupes
arithmétiques des groupes semi-simples déployés*, Ann. Sci. École Norm. Sup. (4) 2 (1969), §5,
Theorem 5.10 and Corollary 5.11, for type \(A_{r+2}\). Here it is used only to define, at each
place, a homomorphism on the Steinberg kernel from a Steinberg symbol.

# Shahidi's operator against the normalized numerator, through the underlying representations

This module restates `exists_shahidiTargetEval_eq_normalized` of the module `ShahidiNormalizedEvaluation` so that Shahidi's operator is written for the underlying representations `π₀.obj.ρ`, `π₁.obj.ρ` of the two blocks, with arbitrary proofs of their smoothness. This form can be instantiated with representations whose bundled smooth structure is given for another topology equal to the canonical one, such as the completion topology of a number field at a finite place. The statement never identifies two bundled smooth representations built over different topologies.

The setting is that of `ShahidiFlatNormalizedComparison`: a p-adic field `K` with its canonical topological data `T₀`, smooth representations `π₀` of `GL_{m+1}(K)` and `π₁` of `GL_{n+1}(K)` for the canonical topology, the two blocks `(π₀, π₁)`, their interchange `τ`, and the balanced parameter `b z`. The normalization is the two-block case of the normalization of intertwining operators by Rankin–Selberg `L`- and `ε`-factors (Mœglin–Waldspurger, *Le spectre résiduel de GL(n)*, Ann. Sci. ÉNS 22 (1989), §I.1, p. 607).

## Definition

- `repNormalizedValue π₀ π₁ Q z g f`: the balanced normalized value `balancedNormalizedValue π₀ π₁ Q z g f`, with its source written as a section for `π₀.obj.ρ`, `π₁.obj.ρ` and its value in the tensor product of the underlying spaces `π₁.obj.V`, `π₀.obj.V`.

## Results

- `exists_shahidiTargetEval_eq_repNormalizedValue`: let `Q` be a normalized presentation of the interchange with witnesses `L`, `e` for `ψ` and the self-dual measure `ν` (`IsNormalizedPresentationWith`), and `ω` central characters of the blocks. Let `h₀`, `h₁` be proofs of smoothness of `π₀.obj.ρ`, `π₁.obj.ρ` for the canonical topology, and `mF` a measurable structure on `K` equal to the canonical Borel structure. Then for every left-invariant measure `μ` heterogeneously equal to `rectangularMeasure ν (n+1) (m+1)` and every proof `hμ` of the modulus scaling law, `c = (ω₀(−1)^{n+1})⁻¹` is nonzero, and there is `a` such that for `Re z > a`, every `f` in the convergence domain of `μ` and every `g`,

  `(normalizingDenominator(b z) · Q.denAt (b z)) • (Shahidi's operator for μ, h₀, h₁ applied to f)(g) = (c · normalizingNumerator(b z)) • repNormalizedValue π₀ π₁ Q z g f`.

## Proof

The hypothesis `IsNormalizedPresentationWith` supplies the inversion pair factors, the self-dual presentation `Q₀` and the cleared identity. With the central characters these are the hypotheses of `exists_shahidiTargetEval_eq_normalized`, whose conclusion is the claim: `π₀.representation` is `π₀.obj.ρ` by definition, the smoothness proofs agree by proof irrelevance, and `repNormalizedValue` is `balancedNormalizedValue`.

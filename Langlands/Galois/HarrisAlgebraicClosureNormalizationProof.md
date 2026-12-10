# Arithmetic normalization over the algebraic closure

`Langlands.GaloisRepresentation.harrisAlgebraicClosureNormalization` proves
`HarrisAlgebraicClosureNormalizationStatement.{uV, uW, uA}`. Its output is a
continuous Galois representation over `PadicAlgCl ℓ` of rank `a (r + 1)` with
`IsClozelAssociatedAt` for the supplied cuspidal class, coefficient identification
and multiplicity. [Statement](HarrisAlgebraicClosureNormalizationStatement.md)

The proof applies `galoisCoefficientExtension` along the identity of `PadicAlgCl ℓ`
to obtain a representation `B` with carrier universe `uV` and the same Euler
polynomials as `W`. The polynomial coefficient map `ιℓ ∘ j` factors through a
completion of `K` by `exists_compatibleCoefficientCompletionEmbedding`. Reversal
commutes with coefficient maps, so the polynomial of `B` has the form required
by `MiddleDegreeNormalization.hasEulerPolynomialAt_twist`.
[Coefficient extension](GaloisCoefficientExtensionProof.md)

The theorem `algebraicHeckeCharacterAvatar` supplies a number field for the
avatar and a family of adic characters. The proof chooses a place above `ℓ` whose
completion embeds continuously into `PadicAlgCl ℓ` compatibly with `ιℓ`, and lets
`χ` be the transported inverse character. At every place where the input
polynomial is specified and the avatar applies, the avatar supplies a uniformizer
`π`, triviality on inertia, and the geometric Frobenius value `ιℓ(μ_w(π))` after
transport. Thus the Euler polynomial of `R = twist χ B` is obtained by scaling
the variable by `ιℓ(μ_w(π))⁻¹`.
[Uniform avatar](AlgebraicHeckeCharacterAvatarProof.md)

In the local twisting lemma, the constant coefficient `1` of the Euler polynomial
forces the leading coefficient of `(P.map j)^a` to be `1`. Reversing the product
of its linear factors and applying the variable scaling cancels `μ_w(π)` in
each factor. The resulting polynomial is the image under `ιℓ` of
`(∏ᵢ (1 − q_w^(r/2) tᵢ X))^a`, which is the power of `clozelEulerPolynomial` for
the given spectrum. The proof intersects the cofinite set from the input
polynomial condition with the complements of the avatar's exceptional set and
the places above `ℓ`. Infinitely many finite places of `E` ensure that some
place in this intersection also lies outside the spectrum's exceptional set.
At that place the degree `a (r + 1)` of the Euler polynomial equals the rank
of `R`.
[Local twisting calculation](HarrisMiddleDegreeNormalizationReductionProof.md)

## Source

L. Clozel, *Représentations galoisiennes associées aux représentations automorphes
autoduales de GL(n)*, Publ. Math. IHÉS 73 (1991), 97–145. Equations (5.2)–(5.3) on
printed p. 131 use geometric Frobenius and its arithmetic normalization.
Equations (5.29)–(5.31) on printed p. 141 give the scalar factor in the
cohomological eigenvalues, and the end of the proof of Théorème 5.3 on printed
p. 142 gives the polynomial power and the twist by an abelian character through
class field theory. The Lean proof uses the inverse avatar of the supplied
algebraic Hecke character to cancel the scalar in its hypothesis. Literature ID
`clozel-1991-selfdual-galois`, SHA-256
`9de7c13c9ae108e481de170327a06e44845cf87a6aabc1d5600176ee695e91ac`.
[Article](https://www.numdam.org/item/PMIHES_1991__73__97_0/)

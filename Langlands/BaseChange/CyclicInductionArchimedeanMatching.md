# Cyclic induction matching at a split infinite place

Let \(p\) be an infinite place of a number field \(K\), let \(F=K_p\),
and let \(E=F\otimes_K L\) for a cyclic extension \(L/K\) of degree \(d\).
Assume the cyclic action splits at \(p\). For \(m>0\), restriction of
scalars gives an embedding \(\iota\colon\mathrm{GL}_m(E)\to
\mathrm{GL}_{md}(F)\) in the basis obtained from a \(K\)-basis of \(L\).
The local transfer factor is `cyclicInductionPlaceFactor`, formed with
the chosen basis, cyclic generator, unitary Hecke character, and phase
element.

`CyclicInductionInfinitePlaceMatchingStatement` says that for each pair of
ambient and inducing Haar measures, every continuous compactly supported
ambient test \(\phi\) admits a continuous compactly supported inducing
test \(f\) with matching orbital integrals. At each \(\gamma\) for which
\(\iota(\gamma)\) is regular semisimple, the inducing orbital integral
equals the weighted ambient orbital integral multiplied by the local
transfer factor, using compatible quotient measures and agreeing
centralizer measures. `cyclicInductionInfinitePlaceMatching` proves this
when the Hecke character has trivial infinite component, the ambient
weight is trivial, and the nonzero phase element has eigenvalue
\((-1)^{m(d-1)}\) under the cyclic generator.

The proof first identifies \(E\) with \(F^d\), where the cyclic
generator acts by the shift. The basis change conjugates \(\iota\) to
the embedding of the standard Levi with \(d\) blocks of size \(m\).
The split factor identity at a trivial local character gives the square
root of the normalized absolute relative parabolic discriminant. The
normalized place absolute value is \(|N_{A/\mathbb R}|\) under the
completion isomorphism \(F\simeq A\), with \(A=\mathbb R\) or
\(A=\mathbb C\). At a complex place this is the square of the complex
modulus.

Transporting the ambient test and the Haar measures to these coordinates
allows `realArchimedeanParabolicOrbitalDescent` or
`complexArchimedeanParabolicOrbitalDescent` to construct the matching
Levi test. The ambient and Levi equivalences transport the centralizer
measures and the compatible quotient measures together. Pulling back the
Levi test along the inducing-group equivalence gives the asserted \(f\).

This is the regular-image descent argument of Henniart and Herb,
*Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)*,
§7.7 (printed p. 169), in the continuous compactly supported framework
with explicit Haar measures.

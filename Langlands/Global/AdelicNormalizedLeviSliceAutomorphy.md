# Automorphy of normalized translated Levi slices

Let \(P_Q=M_QU_Q\) be standard, and let \(K_M\) be the inverse image of
\(K\) in \(M_Q(\mathbb A)\). Assume \(K_M\) is maximal compact and has
Iwasawa coverage for the intrinsic minimal parabolic. The theorem
`normalizedLeviSliceAutomorphy` gives automorphy on \(M_Q(F)\backslash
M_Q(\mathbb A)\) for the normalized outer slice of a function automorphic
on \(U_Q(\mathbb A)M_Q(F)\backslash G(\mathbb A)\). The growth representation
on \(M_Q\) is the restriction of the closed matrix embedding of \(G\).
For \(I\subseteq Q\), `normalizedNestedLeviSliceInductionData` uses a source
automorphic on \(U_I(\mathbb A)M_I(F)\backslash G(\mathbb A)\) with normalized
split-component equivariance. Its slice is automorphic on the intrinsic
parabolic quotient in \(M_Q\) and satisfies the intrinsic split equivariance.
Both statements apply to every relative split point and every \(k\in K\).

First take the unnormalized restriction \(m\mapsto f(mt)\), where
\(t=a_Q(x)k\) for the relative split point \(a_Q(x)\) and \(k\in K\).
The relevant invariance subgroup in the Levi maps into the ambient
invariance subgroup. In the nested case, the intrinsic inner unipotent
maps into \(U_I(\mathbb A)\), and the intrinsic inner rational Levi maps
to \(M_I(F)\) through the standard Levi isomorphism. An
infinite slice is a smooth translated pullback along the Levi map. Its
finite right level is the inverse image of the ambient finite right level
under the Levi map followed by conjugation by the inverse finite part of
\(t\). The relative split point commutes with the Levi, so conjugation by
\(t^{-1}\) sends the inherited infinite compact into the ambient infinite
compact. The infinite-compact translates of the restriction therefore lie
in the image of the finite-dimensional ambient translate span.

The finite parabolic Harish-Chandra map transfers the ambient cofinite
annihilator ideal to the enveloping centre of the Levi. It applies to
all its translated infinite slices because the original function is
left invariant by the outer radical. In the nested case this uses
\(U_Q\subseteq U_I\). The translated pullback also
inherits moderate growth via `moderateGrowth_leviPullback`.

Finally, the inverse half-modulus on \(a_Q(x)m\) factors into a constant
at \(a_Q(x)\) and a character power on \(M_Q(\mathbb A)\). The latter
is the full-parabolic Iwasawa power of the intrinsic family at the
restricted negative half-modulus parameter. The full-parabolic twist
preserves smoothness, compact finiteness, centre finiteness and moderate
growth. Rational points and unipotent points have zero character
logarithm, so the twist also preserves the two left invariance conditions.
Multiplication by the constant factor then gives the normalized slice.

The intrinsic positive split component maps into the ambient inner
one. The normalized-action identity from
`normalizedRelativeLeviSlice_normalizedAction` carries a source fixed by
the normalized action into a slice fixed by the intrinsic normalized
action. Undoing the normalization gives the intrinsic half-modulus
transformation law.

The restriction is Delorme's (3.5)–(3.6), with the split translation in
the successive Levi integration on p. 29. The nested split action also
uses the compatibility of half-moduli in Lemma 3.8(iv).
[Patrick Delorme, *On the spectral theorem of Langlands*, Advances in Mathematics 426 (2023), 109107](https://doi.org/10.1016/j.aim.2023.109107)

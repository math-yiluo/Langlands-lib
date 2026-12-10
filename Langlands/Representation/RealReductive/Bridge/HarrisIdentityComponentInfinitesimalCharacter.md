# Infinitesimal character on an identity-component Harris summand

`harrisIdentityComponentInfinitesimalCharacter` proves
`HarrisIdentityComponentInfinitesimalCharacterStatement`. In block \(\tau\), the embedded
Gelfand element \(\mathrm{gel}(n,k)\) acts on the summand by the lower Verma central character
at the weight \(c \mapsto \mathrm{lamH}(\tau,c) - c + (n-1)/2\).

## Differentiated and enveloping actions

The summand embeds into the compact-finite smooth vectors of the restricted action on its
Hilbert closure by `harrisIdentityComponentSummandEmbedding`. The ambient multiplier
coordinate of an identity-component tangent vector vanishes because its exponential has
multiplier one. The matrix chart therefore identifies its differentiated action under the
summand embedding with the action through `harrisPacketUnitaryPairInclusion`. The proof
extends this identity by complex linearity and then by the universal property of the
enveloping algebra. It transports the block Gelfand element to the centre of the enveloping
algebra of the complexified identity-component Lie algebra.

## Character in diagonal coordinates

The infinitesimal-character hypothesis supplies a regular compact torus element defining
the positive roots and a nonzero highest weight vector in a witness Lie algebra module.
In each block the angles of the regular element are distinct, since equal angles would
make a diagonal root vanish on it. Let \(\sigma\) sort the angles in an increasing sequence.
With this ordering, the positive roots have matrix units \(E_{\sigma(p),\sigma(q)}\)
for \(q<p\). On the angle basis vector represented by \(iE_{\sigma(p),\sigma(p)}\), there
are \(p\) positive roots of value \(i\) and \(n-1-p\) of value \(-i\). Roots from other
blocks vanish there. The half-sum of positive roots has value \(i(p-(n-1)/2)\), and its
restriction to the compact part is computed by `rho_image_comp`.

The witness vector is killed by these lower matrix units. Its eigenvalue for
\(E_{\sigma(p),\sigma(p)}\) is
\(\mathrm{lamH}(\tau,\sigma(p))-p+(n-1)/2\), by the \(\lambda-\rho\) weight condition.
This is the shifted permutation in `VermaShifted.shift` of the weight in the theorem.
`VermaShifted.character_action_perm` computes the Gelfand scalar on the witness, and
`VermaShifted.character_shift` removes the shifted permutation. Evaluating the given
infinitesimal character on the same nonzero vector identifies its value with this scalar.
The intertwining identity and injectivity of the summand embedding give the asserted
endomorphism equality on the summand.

The discrete-series parameter setting comes from Harish-Chandra's compact Cartan character
formula. [Harish-Chandra, *Discrete series II*, §41, Theorem 16,
p. 96](https://doi.org/10.1007/BF02392813)

The highest weight computation uses the half-sum shift and Weyl invariance of central
characters in lower Verma coordinates. The corresponding highest weight and
Harish-Chandra homomorphism arguments appear in A. W. Knapp, *Representation Theory of
Semisimple Groups*, Princeton University Press, 1986, Chapter VIII, §5, pp. 219–221,
particularly (8.25)–(8.26).

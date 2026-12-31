# Changing the rational splitting in the relative factor

Langlands–Shelstad (1987), Lemma 3.2.A (p. 22), treats a choice that
is common to the two pairs of §3.7. The splitting of the simply connected
cover $C=G_{\mathrm{sc}}^*$ enters the individual $\Delta_I$ factors.
The ratio
$$
 \frac{\langle\lambda_d(T_{\mathrm{sc}}),s_T\rangle}
      {\langle\lambda_d(\bar T_{\mathrm{sc}}),s_{\bar T}\rangle}
$$
is unchanged under conjugation of the splitting. The other terms of the
relative product have no argument $d$.

## The conjugation data

`IsSplittingConjugation d d'` expresses the change in the coordinates
used for the cocycle of §2.3. Both splittings are rational. The element
$g\in C(K)$ carries the second pinned torus to the first by conjugation,
with the indicated isomorphism $e$. The root index bijection carries the
positive roots to the positive roots. Pullback along $e^{-1}$ identifies
the roots, and pushforward along $e$ identifies the coroots. Each Tits
representative for the first pinning is carried by $g^{-1}$ to one for
the second (see §2.1). Only existence of a corresponding Weyl element
is used, as in `IsSplittingCocycle`. Finally $g\sigma(g)^{-1}$ is central
for every $\sigma\in\mathrm{Aut}(K/F)$.

This orientation replaces a conjugator $h$ from the first pinned torus
to the torus of the pair by $hg$. The correction in (2.3.1) is thus
$g\sigma(g)^{-1}$. The transport conditions concern the pinned data.
They make no assumption about equality of splitting classes or pairings.
The statements take this geometric conjugation as input and do not assert
that such data exist between arbitrary pinnings.

## The two statements

`Weil.InnerFormSplittingChangeStatement` is for a nonarchimedean local
field of characteristic zero. `Arch.Weil.InnerFormSplittingChangeStatement`
is for a characteristic-zero field isomorphic to the real or complex field.
Both use a separable closure $K$, the Weil transfer data, and the relative
invariant of §3.4 on the quotient of the two simply connected tori. The
second statement uses the sign pairing and the place exponent of
[ArchFactors](ArchFactors.md).

Fix the inner twist, the two pairs with strongly regular group elements,
the data for the dual identification, the torus correspondence and the
absolute value. Compare a witnessed relative value for $d$ with a witnessed
relative value for $d'$ under `IsSplittingConjugation d d'`. The choices
at the pairs and the twisting cochains can also differ. The conclusion is
equality of the relative values. This combines Lemma 3.2.A with the
choice comparison of Theorem 3.7.A. It includes the identity twist and
makes no splitting-independence claim for the absolute product.

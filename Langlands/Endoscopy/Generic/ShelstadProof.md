# Proof of Whittaker rebasing for real packets

`Langlands.Endoscopy.Generic.shelstad` proves `ShelstadStatement`. The
relative identity and the normalization on generic members are hypotheses,
as is the existence of a generic basepoint. They correspond to the ratio
in Corollary 11.1(i) and the Whittaker normalization in Theorem 11.5 of
Shelstad, *Tempered endoscopy for real groups III*, pp. 38–39 and 41–42.
The resulting trace formula corresponds to Corollary 11.6.

For the supplied generic basepoint $i_0$, specialize the ratio identity
at $b=i_0$ and cancel $\Delta(t,i_0)=1$. This identifies the label ratio
at $q(t)$ with $\Delta(t,a)$. On a line the trace of the scalar times the
identity is the scalar, yielding the absolute trace formula. For any other
generic index the same normalization makes this ratio one. Surjectivity of
$q$ gives equality of the initial characters on all of $S$, so injectivity
of the labels gives equality of the indices. The trace formula at $i_0$
and surjectivity give the trivial trace there. For a family of equivalent
representations, `Representation.char_iso` transports this trace at $i_0$.
Only the equivalence at $i_0$ is needed, since uniqueness was proved
among all generic members independently of their traces.

## Smooth vectors

`isGeneric_iff_continuousFunctional` transports a linear functional in both
directions along `DerivativeSmoothVectors.toSmooth`. This linear equivalence
is the identity on underlying vectors, so the functional stays nonzero and
the transported group action gives the same Whittaker equation. The equivalence
`continuous_iff_isContinuousOnSmoothVectors` identifies continuity in the
word-derivative topology with the finite derivative bound used in
`Langlands.Archimedean.IsGeneric`. This uses the topology of
`DerivativeSmoothVectors` throughout the continuous functional criterion.

`shelstadSmooth` applies the result to those actions. It translates the
basepoint hypothesis to existence of a continuous functional and translates
back in the generic normalization hypothesis. It gives `ContinuousStrong`
for the explicitly rebased lines without assuming generic uniqueness.

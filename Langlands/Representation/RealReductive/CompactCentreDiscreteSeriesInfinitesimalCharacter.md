# Infinitesimal characters in a compact central product

The infinitesimal-character condition is expressed by the action of the
enveloping centre on a vector of highest weight \(\lambda-\rho\).
See Knapp, *Representation Theory of Semisimple Groups* (1986), §VIII.5,
Lemma 8.17 and Theorem 8.18, printed pp. 219–221.

In the compact central product, the positive roots come from the derived
Cartan. The proof pulls the semisimple witness module back along
`shiftedEnvelopingProjection`, which preserves the derived generators and
evaluates the Lie centre at the central part of \(\lambda\). This preserves
annihilation by the positive root spaces and adds the central part of the
Cartan weight. The split weight vanishes because the split component of the
Lie algebra is zero.

The Harish-Chandra-space equivalence intertwines the derived Lie algebra
action. The differential of the actual central torus character supplies
the central scalar. Together they identify the ambient enveloping action
with the conjugate of the pulled-back derived action. In
`discreteSeries_infinitesimalCharacter`, the resulting character of the
ambient enveloping centre is the derived character composed with
`shiftedEnvelopingCentreProjection`.

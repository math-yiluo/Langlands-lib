# Linear independence with the prescribed Haar measure

`localIndependence` proves `LocalIndependenceStatement`, the character
comparison input used in the proof of AGIKMS Lemma 1.10.2 (pp. 31–32).
The indices are admissible irreducible isomorphism classes. Repeated
occurrences of the same class in a packet contribute to a single
coefficient in the character comparison.

`LocalGroup.theta` uses the prescribed measure `L.haar`. The finite-family
independence theorem requires a regular Haar measure, while `LocalGroup`
assumes only the Haar property. It suffices to match measures on sets
with compact closure.

`onTests` compares the integrated actions for two Haar measures agreeing
on sets with compact closure. For a test \(f\) and a vector \(v\), every
nonzero fiber of \(x\mapsto f(x)\pi(x)v\) lies in the support of \(f\)
and thus has compact closure. Its contribution to the finite sum for the
integral agrees for the two measures. The zero fiber contributes zero.
The two operators therefore have the same trace on every test.

In `localTheta`, take \(\mu = \mathtt{Measure.haar}\) and set
\(\nu = \mathtt{haarScalarFactor}\,(L.\mathrm{haar})\,\mu \cdot \mu\).
The factor is positive, so \(\nu\) is a regular Haar measure.
`measure_isMulInvariant_eq_smul_of_isCompact_closure` gives the agreement
between `L.haar` and \(\nu\) needed for `onTests`.

Enumerate each finite set of classes by a finite ordinal.
An isomorphism of two chosen models
would identify their classes and hence their indices. The finite family
of pairwise inequivalent admissible irreducible models satisfies
`Character.finiteFamilyLinearIndependence` for the scaled regular
measure. Transport this independence back along the enumeration using
`onTests`, and apply the finite subset criterion for linear independence.

Finally, evaluation on all Schwartz–Bruhat tests embeds distributions
linearly into the space of complex-valued functions on tests. This
embedding preserves linear independence and gives the assertion for the
packet table at every key, since `Points.spectrum` defines each character
by evaluating the corresponding distribution.

The application is in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
`agikms-2410-13504-v3-pdf`, Lemma 1.10.2, printed pp. 31–32, PDF SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

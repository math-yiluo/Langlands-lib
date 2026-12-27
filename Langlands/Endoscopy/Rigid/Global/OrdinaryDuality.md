# Ordinary Tate–Nakayama and the localization formula

`ordinaryDuality` derives the ordinary case of Kaletha, *Global rigid
inner forms and multiplicities of discrete automorphic representations*,
§3.7, Theorem 3.7.3 (p. 47), **assuming** `CanonicalClassStatement` and
`TorusDualityStatement`. Fix a number field, embeddings admitting an
admissible tower, and a torus $S$. There is an additive isomorphism

$$
N\colon Y[V_{\bar F}]_{0,\Gamma,\mathrm{tor}}\longrightarrow H^1(F,S)
$$

in the ordinary cocharacter model of [OrdinaryNormalization](OrdinaryNormalization.md).
It has the prescribed global cup formula `IsOrdinaryTate`. For every
place $v$ and cocharacter class $x$ it satisfies

$$
d_v(\operatorname{loc}_v N(x))=l_v(x).
$$

Here `ordinaryH1Localization` restricts Galois cocycles and extends their
coefficients. The lattice map $l_v$ is `ordinaryLatticeLocalization` of
[OrdinaryPair](OrdinaryPair.md). The local map $d_v$ is `localOrdinaryTate`,
the isomorphism from ordinary local cohomology to torsion coinvariants
specified by the local fundamental cocycle with the place invariant.

First `localTorusFamily_ordinary` proves a local identity without either
global hypothesis. For the completed pair $[1\to S_v]$, lift a torsion
class to a cocharacter and choose a splitting level and fundamental
cocycle. At this level the local rigid family and $d_v^{-1}$ both use
the same Tate–Nakayama cochain. Thus the rigid image is the inflation
of $d_v^{-1}$ applied to the corresponding ordinary class.

Globally, take the canonical gerbe and apply the ordinary square to
$[1\to S]$. Its upper map is the identity, so the rigid isomorphism on
this pair equals inflation of $N$. Localize this equality and use the
second diagram of Theorem 3.7.3 and the local identity. Localization
commutes with inflation by the left square following (3.19) on p. 43.
Injectivity of local inflation gives the displayed formula.

Finally `ordinaryH1Localization_support` uses surjectivity of $N$,
finite support of $l_v(x)$ and injectivity of $d_v$ to deduce that any
ordinary global torus class localizes to the identity almost everywhere,
under the same hypotheses.

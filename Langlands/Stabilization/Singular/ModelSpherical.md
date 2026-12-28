# Ramified spherical cancellation in an integral pinning

`ModelSphericalStatement` combines the torus comparisons with the ramified
vanishing argument of Kottwitz, *Stable trace formula: elliptic singular
terms* (1986), Proposition 7.5, pp. 387–389. It gives a criterion in terms of
based inertia for a specified model, pinning and elliptic torus.

Let $F$ be a characteristic zero nonarchimedean local field with its valuation
and topology, $L=\overline F$, and $M$ a `DiagramPinned` over $F,L$ with
connected reductive group $G$ and rational chamber. Assume a reductive
integral model $N$ over $\mathcal O_F$ and a `LiePinnedModel`, that is, a
closed relative torus in $N$ identified on the generic fibre with the pinned
torus $T_0$ compatibly with the embeddings. Assume a closed split torus $S$
of the model, maximal split on both special and generic fibres, with the
generic inclusion factoring through $T_0$ over $F$.

Take $x\in G(F)$ whose full centralizer $I$ is connected reductive. Choose
$a$ as in `Choice F I`, with maximal torus $T$, satisfying `IsEllipticChoice`
over $L$ (no nonzero invariant cocharacters of the torus in the simply
connected cover).

There exist $g\in G(L)$, a conjugation identification $c:T_L\simeq T_{0,L}$
by $g$, and `LieGeometricCoordinates` with cocharacter identification inverse
to that induced by $c$. For **every** common finite Galois splitting field
$E/F$ of the two tori with a compatible embedding into $L$ and local
`TopologicalData`, these coordinates define a twist $U$. Its pinned action
is trivial on inertia. Given any Galois-fixed dual element $\kappa$ for the
algebraic fundamental group of $I$, restrict it to $T$ and transfer it by the
cocharacter identification to the fixed dual of the original action of $U$.
If `HasRamifiedInertia` holds there (a nontrivial induced action on the
based endoscopic datum for some base), then `HasModelCancellation` holds.

This conclusion uses the rational point topology. The rational classes in
the geometric class are finite and admit representatives. The weight $W$
from the transporter pairing `IsSingularWeight` exists and is unique. There
is an $F$-automorphism $u$ of $G$, given geometrically by conjugation by an
element of $T_0(L)$, preserving $K=N(\mathcal O_F)$. For every complex
bi-$K$-invariant function $f$ and every system of representatives $y_c$,
`VanishesWithTransport` gives

$$
\sum_c W(c)\,e(G_{y_c})\,O_{y_c}(f)=0.
$$

Here the integrals use the Borel structure, a common regular two-sided Haar
measure, regular two-sided centralizer Haar measures and compatible quotient
measures. The centralizer measures must correspond under $u$ followed by
rational conjugation whenever this identifies representatives, as specified
in `VanishesWithTransport`. The statement does not assert convergence for
arbitrary functions or construct the initial model, pinning or elliptic choice.

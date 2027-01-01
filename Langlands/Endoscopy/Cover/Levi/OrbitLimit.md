# The canonical orbit set and its label map

T. Kaletha, *On L-embeddings and double covers of tori over local fields*,
Amer. J. Math. **148** (2026), pp. 1277–1278, Lemma 6.1.1(3),
Definition 6.1.2 and Remark 6.1.3 (`kaletha-tori-double-covers-2026`,
SHA-256 `7527592265a5df3f5175e654c869a3a964faca2b915b26b7cdf84a9b06bcaa03`).

For a twisted Levi $i:M\to G$, take $K$ to be a separable closure of $F$.
`LeviOrbitLimit K i` realizes $R(M_{\mathrm{ab}},G)$ as the set of
families $x=(x_a)_a$ over all maximal tori of $M$ defined over $F$ with
their inclusions. Each component belongs to the actual Weyl orbit set
$R_{S_a}$ over $K$. The condition is $f(x_b)=x_a$ for every transition
$f:R_{S_b}\to R_{S_a}$ induced by conjugation in $M(K)$. Compatibility
uses the orbits themselves and therefore preserves their distinction even
when labels coincide.

`LeviOrbitLimitStatement` includes nonemptiness of the system of tori,
the identity and composition laws for transitions, and finiteness of the
limit. For every presentation $q:M\to A$ of the abelianization it gives
a unique `CoverDatum` on $A$ satisfying `IsLeviLimitDatum`. This means
that at each torus there is an orbit model and the evaluation map
$x\mapsto x_a$ is a bijection preserving the Galois action, negation and
labels for every such model. In particular the label of a family is the
character $\varphi_M(x)$ of Definition 6.1.2, read in any one component.

These properties express the consequences of the unique conjugation
comparisons in `LeviOrbitTransitionStatement`. A single component determines
a compatible family by transport to every other torus. Identity and
composition ensure this is inverse to evaluation. Hence the finite signed
set and its labels can be transported from any component, and all choices
give the same structure. The index type of families lives one universe
above the fields because it quantifies over group schemes. Each evaluation
identifies it with a finite index type in the universe of the fields.

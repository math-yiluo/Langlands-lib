# Descent of the local invariant through z-extensions

Let $F$ be a nonarchimedean local field and $K$ a separable closure. For a
connected reductive $F$-group $G$, `HasReductiveInvariant` relates a locally
constant class $x$ in $H^1(F,G)$ to a torsion element $a$ in the Galois
coinvariants of the algebraic fundamental group. There must be a z-extension
$p:H\to G$ and a lift $y$ of $x$ to $H^1(F,H)$ with cocenter invariant $b$
such that $p_* b=a$. Here `HasCocenterInvariant` tests $b$ against every
morphism to a torus using the normalized torus class map.

`ReductiveInvariant` says that this relation defines an injection, natural
for every homomorphism of connected reductive groups. For a torus the value
is its normalized class followed by `torusToReductive`. Surjectivity for a
general group is a separate issue.

`ReductiveInvariantStatement` states a conditional reduction. It assumes
torus duality, the torus and cocenter comparisons on fundamental groups or
their torsion coinvariants, the comparison of local cocycles, injectivity on
cohomology for the cocenter projection in the simply connected derived case,
and the resulting cocenter invariant statement. The other premises are the
regular z-extension, simultaneous lift, refinement and injectivity statements
for z-extensions.

The construction follows the second stage of Kottwitz, *Stable trace formula.
Elliptic singular terms* (1986), Theorem 1.2, pp. 368–370. There the field has
characteristic zero and functoriality is formulated for normal homomorphisms,
with an additional assertion for maximal tori. Here the explicit premises
allow a reduction in arbitrary characteristic. Composing the torus tests with
a homomorphism gives compatibility of cocenter invariants upstairs. Refining
two lifted classes along a homomorphism thus compares their images downstairs,
including independence of the chosen lift and extension for the identity.
Simultaneous lifting gives existence and reduces injectivity to injectivity
on torsion coinvariants for the projection and separation upstairs. For a
torus target, the projection itself provides the torus test fixing the sign.

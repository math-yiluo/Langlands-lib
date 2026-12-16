# Characterizing a local class by maps to tori

Write $A(H)=(\pi_1(H)_\Gamma)_{\rm tors}$, with the Galois group of a
separable closure of a nonarchimedean local field $F$. For $x\in H^1(F,H)$
and $a\in A(H)$, `HasCocenterInvariant` requires that for every morphism
$q:H\to T$ to a torus the image of $a$ agree in $A(T)$ with the normalized
torus class of $q_*x$. The comparison to $A(T)$ is `torusToReductive`.
Normalization means `IsTorusClassMap`, which uses the exponential boundary,
evaluation cup and local invariant. The test ranges over every class map
satisfying that characterization.

`CocenterInvariantStatement` concerns connected reductive $H$ with simply
connected derived group. It asserts that for every locally constant
cohomology class $x$ there is a unique such $a$, and two classes giving the
same $a$ are equal. The premises are `TorusDualityStatement`,
`TorusFundamentalStatement`, `CocenterClassesStatement`,
`LocalCocycleComparisonStatement` and `CocenterH1Statement`.

This formulation comes from the first stage of the proof of Theorem 1.2 in
Kottwitz, *Stable trace formula: elliptic singular terms* (1986), p. 369.
The argument there uses the quotient by the derived subgroup. Testing by
all maps to tori is suggested by their factorization through this quotient.
On the lattice side the quotient induces an isomorphism under the cocenter
comparison premise. On the cohomology side the injectivity premise separates
classes. Unlike the field convention on p. 368 the stated reduction permits
positive characteristic. It makes no assertion that every element of $A(H)$
is attained.

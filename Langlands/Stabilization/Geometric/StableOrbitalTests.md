# Stable orbital sums and cuts on Hecke tests

Arthur, *A stable trace formula I. General expansions*, §1, pp. 17–19
and 21, identifies the orbital part of the invariant basis with ordinary
classes modulo the central torus. The choice of basis fixes the ratios
of orbital measures in (1.4). On a strongly regular stable class the
compatibility in (1.6) makes this ratio the same for the ordinary classes
in the sum, when using lifts in a fixed stable class upstairs.

## Strongly regular indices and stable nullity

For a global $K$-group $G$ with central data $(Z,\zeta)$ and a finite
place set $S$, `StableRelated` compares lifts place by place. After
multiplication by a point of the local central torus the two points must
be geometrically conjugate using the frame, also when they belong to
different components. `RegularModTorus` expresses strong regularity on
the quotient by conditions on a lift $x$. At each place the full
centralizer of $x$ must be a torus and the only geometric torus point
$t$ with $tx$ conjugate to $x$ must be $1$. The second condition accounts
for the full centralizer after projection. Indeed, over the algebraic
closure the inverse image of the projected centralizer consists of the
$g$ with $gxg^{-1}=tx$ for some $t\in Z$. Under these conditions it
is the torus centralizing $x$, whose quotient by $Z$ is again a torus.
Conversely the inverse image of a torus centralizer under the central
quotient is a torus, so it commutes with $x$. This explains the choice
of lift conditions. The module does not construct a quotient scheme.

A `RegularStableClass` supplies a finite nonempty set of compatible
ordinary indices `ζ.OrbitalClass S`, with regular lifts, pairwise stable
relatedness, and saturation under this relation. Finiteness is part of
the data. For the distribution basis `D` set
\[
  L_\delta(f)=\sum_{c\in\delta} f_G(c),\qquad
  N=\bigcap_\delta\ker L_\delta .
\]
These are `regularStableSum` and `regularStableKernel`. In the conventions
of (1.6) changing to a lift of the stable class rescales the entire sum
by a nonzero factor, preserving its kernel.

`stableOrbitalKernels_of_regular` assumes `D.stablyNull = N` and proves
`StableOrbitalKernels` at any place of $S$. For each $L_\delta$ take
the union of the ordinary classes in the sum. Its points are pairwise
geometrically conjugate modulo the torus at that place. If the support
of a test misses this union, `D.orbitalSupport` kills every summand.

## Cuts and central translations

`hecke_stableCutoffs` proves the stable cutoff condition for the Hecke
space at a finite place in $S$. The frame isomorphism from a component
to itself is idempotent by composition, hence the identity by injectivity.
Thus stability of the clopen set implies invariance under multiplication
by the local torus, and `hecke_finiteCut` applies.

For the rational central translations of Arthur, *A stable trace formula
III. Proof of the main theorems*, §2, pp. 15–16,
`CompatibleOrbitalTranslation` specifies how the ordinary orbital measures
transform. For each $z$ bounded outside $S$ and each $\delta$ it asks for
a bijection onto the indices of another stable class $\delta'$ induced by
central multiplication and a single unit $a$ such that
$(f_z)_G(c)=a f_G(zc)$ on those indices, where $f_z(x)=f(zx)$.
`classTranslate_mem_stablyNull` reindexes the finite sum to get
$L_\delta(f_z)=aL_{\delta'}(f)$, and applies the kernel characterization
to the chosen representative of a quotient class. The ordinary measure
transport and the identification of the given stably null space with
$N$ are explicit hypotheses of this result.

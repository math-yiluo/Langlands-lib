# Transferring nonvanishing to a projective resolution

This internal application of dimension shifting continues the map test
in `VoganFirstDerived`. It prepares for testing submodules of the standard
summands in Vogan, *Representations of Real Reductive Lie Groups* (1981),
Theorem 6.6.15, printed pp. 420–421, using a resolution of the submodule.

Let $I$ be an injective resolution of $C$ and $E$ a test resolution of
$T$ whose terms are projective for maps to modules in the universe of $I$.
`TestResolution.class_of_injective` proves that nonzero cohomology of
$\operatorname{Hom}(T,I)$ in degree $n$ implies nonzero cohomology of
$\operatorname{Hom}(E,C)$ in that same degree. `PreBoundary` expresses
factorization through the outgoing differential, with zero as the only
boundary in degree zero. `HasNonzeroClassTo` asserts the existence of a
cocycle outside these boundaries.

At an intermediate quotient $p:E_m\to Y$, lift a cocycle from $Y$ in
positive degree along the preceding differential of $I$ after composing
with $p$. Restriction of this lift to the kernel of $p$ lowers the degree
by one. If this restriction were a boundary, `remove_boundary` would give
a primitive on $Y$. This proves `HasNonzeroClass.shift` and permits
iteration until the remaining degree is one.

For the last step, write $i:C\to I^0$ for the inclusion and $g:E_m\to I^0$
for the lift. The composite with $d_m:E_{m+1}\to E_m$ factors through $i$
by a map $f:E_{m+1}\to C$. It is a cocycle by injectivity of $i$. If
$f=b d_m$, the difference $g-i b$ vanishes on the kernel of $p$, so it
descends to a primitive on $Y$. This contradicts the nonvanishing at degree
one and proves `class_one`. For initial degree zero the cocycle pulled back
along the augmentation factors through $i$ directly, and the factor is
nonzero because the augmentation is surjective.

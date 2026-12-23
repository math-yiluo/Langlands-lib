# Double classes in the descent set

`Langlands.Stabilization.Descent.DescentDoubleClassesStatement` gives the
parametrization in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VII.7.3, p. 875, and VII.7.5(6)–(7), p. 879.

`DescentInclusion` models the inclusion $j:I^\star(\bar F)\to G(\bar F)$
on points. It takes groups with an action of $\Gamma$ by automorphisms,
an injective equivariant homomorphism $j:I\to G$, and local constancy of
the orbit maps $\Gamma\to G$. In the application $\Gamma=\Gamma_F$ acts
on discrete geometric points. There is no connectedness assumption on $I$.

`Y` consists of the $y\in G$ with $y\sigma(y)^{-1}\in j(I)$ for every
$\sigma$. The unique preimage of this boundary in $I$ defines `cocycle`.
Its class `invClass` belongs to `StableOrbit.LocallyConstantH1` with the
left cocycle convention. The map `doubleClass` takes $y$ to its class
in $j(I)\backslash G/G^\Gamma$.

The statement identifies the image of `doubleClass` bijectively with
`kernelSet`, the fibre of the neutral class under
$H^1(\Gamma,I)\to H^1(\Gamma,G)$ on locally constant classes. The
equivalence sends the double class of $y$ to `invClass` of $y$. The
statement also gives the boundary formula, the equality criterion for
two invariant classes, and the range of `invClass`.

For any subset $S$ of `Y`, let $R$ be any subset on which `doubleClass`
is injective and which meets exactly the double classes meeting $S$.
Then `invClass` maps $R$ bijectively onto the image of $S$. Taking
$S=Y^\star[d_V]$ gives the restriction used on p. 879. Identifying this
image with the set defined by the abelianized local and global conditions
of VII.7.5(2)–(4) requires additional comparison results.

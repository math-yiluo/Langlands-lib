# Injectivity when one stabilizer realizes the action on coefficients

This is a sufficient condition for injectivity of the cocharacter
localization maps used in Kaletha, *Global rigid inner forms and
multiplicities of discrete automorphic representations*, §3.7, Theorem
3.7.3 and Corollary 3.7.4. It applies in the ordinary case, where all
coefficients belong to the inner subgroup, and requires the additional
hypothesis `FullDecomposition` at some position $a$. This says that the
stabilizer of $a$ has the same image on the coefficient group as the full
acting group. For example, in a sign action it suffices that one stabilizer
element acts by negation.

Write $[x,y]$ for the class of the divisor with coefficient $y$ at $x$ in
the ambient quotient of [PlaceDivisors](PlaceDivisors.md). `differenceAt`
assigns $[x,y]-[a,y]$ to $y$. The position $\sigma a$ is in the same orbit
as $a$ under the kernel of the coefficient action. Indeed, take an element
$\tau$ fixing $a$ with the same action as $\sigma$ and use
$\sigma\tau^{-1}$. Thus $[\sigma a,z]=[a,z]$ for inner $z$. Subtracting
the augmentation relation at $a$ from the one at $x$ now gives

$$
[\sigma x,\sigma y]-[a,\sigma y]=[x,y]-[a,y].
$$

For $\sigma$ fixing $x$ this shows the difference descends to the local
quotient at $x$ (`sectionAt`). The same identity shows that transporting a
term to the chosen position and then using `sectionAt` recovers its original
difference. Sum over the finitely many orbits meeting the divisor. All
terms at $a$ cancel by degree zero, so if every localization is zero the
divisor class vanishes. `localizations_injective` applies this argument to
the map on torsion groups.

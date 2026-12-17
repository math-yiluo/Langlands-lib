# Haar traces on the outer coset

`Langlands.Endoscopy.Outer.CosetTraceStatement` concerns a packet table
at an even orthogonal key of positive standard degree. Put $G$ equal to the
group of local points, $H$ equal to its specified open identity subgroup,
and choose $\varepsilon\in G\setminus H$. For a representative $s$ of
negative determinant, `Spectrum.Support` asks that a test vanish on $H$.
The proposition says that precisely these tests have a unique expression
`outerTest`$(\varphi)$ with $\varphi\in C_c^\infty(H)$. This expression
uses `Tempered.cosetTest`, extending by zero and translating on the left,
so its value at $\varepsilon h$ is $\varphi(h)$. The index-two property
comes from the packet table at positive degree.

The proposition also states support for every such translated test and
gives its individual character value. With $dh$ the pullback under the
inclusion of the given Haar measure on $G$, the formula is

$$
  \Theta_\pi(\operatorname{outerTest}(\varphi))
  = \operatorname{tr}\!\left(\pi(\varepsilon)
      \int_H \varphi(h)\pi(h)\,dh\right).
$$

`cosetTrace` is the right side expressed by `BaseChange.twistedDistribution`
on the entire restricted representation. Admissibility passes to the open
subgroup. The factor $\pi(\varepsilon)$ acts on the left, and the restricted
measure introduces no additional factor of two. No involutivity or pinning
of the representative is required for this formula. This file states the
proposition without proving it.

This is an internal application of the coset formula in
`Tempered.CosetRestrictionStatement` to the support and twisted character
conventions of Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local
intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, §1.6, pp. 22–23. The citation is
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

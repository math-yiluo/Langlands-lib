# Power maps through a central isogeny

The covering comparison in Waldspurger, *À propos du lemme fondamental
pondéré tordu*, §4.4, pp. 144–146, involves lifting points through the
product with the connected centre. To control powers on rational points
one can first descend a morphism of schemes. This is an auxiliary
construction for an arbitrary central isogeny \(\pi:A\to G\).

Assume that \(n\) kills the kernel on all test schemes.
`PowerSection` records a morphism of schemes \(d:G\to A\) over the base
such that \(d\pi(a)=a^n\) and \(\pi d(g)=g^n\). No multiplicativity
of \(d\) is imposed.

If \(\pi(a)=\pi(b)\), then \(ab^{-1}\) is central and its \(n\)-th power
is trivial. Hence \(a^n=b^n\). `exists_powerSection` descends the
power morphism on \(A\) along the finite faithfully flat morphism
\(\pi\) using this equality. The other composition identity follows
after precomposing with \(\pi\), which is an epimorphism.
`PowerSection.lift_pow` checks compatibility with all natural powers
by the same cancellation. For a central product, `pair_product` and
`product_pair` give the two identities in the coordinates of the two
factors on any test scheme.

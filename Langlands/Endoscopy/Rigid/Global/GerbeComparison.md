# Comparing representatives of an extension class

The opening of §3.6 of T. Kaletha, *Global rigid inner forms* (2018),
uses the freedom to choose any extension in a given class. Write
$A=P(\bar F)$ and $\Gamma=\operatorname{Gal}(\bar F/F)$.
`PExtension.Iso` is a continuous group isomorphism between extensions
that induces the identity on $A$ and on $\Gamma$.

Given a continuous section $s$ of $E$ with normalized factor set $c$,
`Iso.ofSection` sends $(p,\sigma)$ in the cocycle extension to
$i_E(p)s(\sigma)$. The factor set identity forces $s(1)=1$. The
conjugation action and the factor set identity give multiplicativity,
and the short five lemma for cocycle extensions gives bijectivity.
The map is continuous by the product description. It is a homeomorphism
since the source is compact and the target is Hausdorff.
`Represents.nonempty_iso` applies this twice and compares the two
cohomologous factor sets by `BandCocycle.exists_equiv`.

Suppose $E$ represents a class and $e,f:E\to D$ are two such
isomorphisms. `Iso.difference` writes
$$f(x)=i_D(a(x))e(x).$$
The function $a$ is continuous because the inclusion of the compact
band is an embedding. Multiplicativity gives
$a(xy)=a(x)\,\pi_E(x)a(y)$, where the second factor denotes the action
of $\pi_E(x)$ on $a(y)$. Both maps preserve inclusions, so $a$ is
trivial on the band. Composing with a continuous section thus gives a
continuous crossed homomorphism $b$ on $\Gamma$ with $a=b\circ\pi_E$.

Under `GlobalBandH1Vanishes`, write $b(\sigma)=p^{-1}\sigma(p)$.
Substitution and the conjugation action give `Iso.conjugate`, namely
$$f(x)=i_D(p)^{-1}e(x)i_D(p).$$
Only this last step uses the vanishing hypothesis of Proposition 3.4.6.

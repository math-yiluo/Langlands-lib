# Cartan shifts avoiding root walls

For a complex root value $a$, set $b=a/(1+|a|)$ (`compressRoot`). Define `shiftedRootFactor` by
$$
 H(b,z)=1-|b|-b e^z.
$$
This is the continuous extension to the closed disk of the shifted denominator factor $(1-a e^z)/(1+|a|)$ expressed in the compressed coordinate. Each family of compressed values has a limit along any ultrafilter, by compactness of the disk.

Consider a θ-stable Cartan with a finite family of roots $\alpha_i$, and a family $g_n$ in its Cartan subgroup. Suppose $a_i(n)=\xi_{\alpha_i}(g_n)\ne 1$ for every $i,n$. For any ultrafilter on the index type, `exists_open_cartan_shifts` finds limits $b_i$ of the compressed values and a nonempty open set $U$ in the Cartan algebra such that

* $H(b_i,\alpha_i(x))\ne 0$ for every $x\in U$ and every $i$.
* Eventually, for every $x\in U$, $0\le t\le1$ and every $i$, we have $a_i(n)e^{t\alpha_i(x)}\ne 1$.

For each root choose a signed real or imaginary part $\ell_i$ strictly positive on $\log a_i(n)$ eventually. This is possible by the ultrafilter property and nonvanishing of the logarithms. Impose small bounds on $|\alpha_i(x)|$ and, for roots whose values tend to one, require $\ell_i(\alpha_i(x))>0$. These conditions are open. By `eventually_exists_cartan_root_log` one vector realizes the required principal logarithms at an index where all sign conditions hold. A sufficiently small positive multiple lies in the desired open set.

To verify that the bounds can be chosen, first suppose $H(b_i,0)\ne 0$. Continuity gives a neighborhood of $b_i$ and a disk about zero on whose product the factor remains nonzero. Otherwise $b_i=1-|b_i|\ne 0$, and dividing the compressed values by one minus their moduli shows $a_i(n)\to 1$. The signed component of $\log a_i(n)+t\alpha_i(x)$ stays strictly positive on the segment. Taking both summands of norm less than $\pi/2$ ensures that the principal logarithm inverts the exponential there. The same argument for $\alpha_i(x)$ itself proves nonvanishing of the limiting factor. Finiteness makes the eventual segment assertion simultaneous.

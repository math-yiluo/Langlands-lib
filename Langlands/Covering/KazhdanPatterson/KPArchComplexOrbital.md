# Regular powers on the complex centralizer quotient

Let $e:E\simeq\mathrm{GL}_k(\mathbb C)$ be a topological group
isomorphism and suppose $p^{-1}e(x)p=\operatorname{diag}(a)$ with
distinct entries. Write $D$ for the Weyl discriminant and $\nu$ for any
regular right invariant measure on $E_x\backslash E$. For every power $m$
for which $a^m$ has distinct entries and every continuous bi-unitary
invariant function $F$, `complex_power_orbital` gives

$$
 |D(e(x)^m)| \int_{E_x\backslash E} F(e(y^{-1}xy)^m)\,d\nu(y)
 = c\,\mathcal A F(\log |a^m|).
$$

Here $\mathcal A$ is `abelTransform`. The constant $c$ is independent of
both $m$ and $F$. The integral uses the total Bochner convention. The
absolute value is the ordinary complex modulus.

The proof extends the change of eigenbasis in `KPArchSplitQuotient` to
arbitrary complex rank. The map `diagonalCosets` sends the class of $y$
to that of $p^{-1}e(y)$ in the diagonal quotient. It transports regularity
and right invariance. Under its inverse the integrand at $g$ becomes
$F(g^{-1}\operatorname{diag}(a^m)g)$, a right unitary invariant function.
Apply `exists_integral_upperCoset` and then `weyl_upperOrbital`, using
conjugation invariance of the discriminant.

For $n>0$ with $a^n$ having distinct entries, `radial_powers_orbital`
compares the $(j+1)$-fold convolution of `radialSource` at $x$ with that
of `radialTarget` evaluated on the $n$-th powers of conjugates of $x$.
Both convolutions use the same Haar measure in the complex model. After
the respective Weyl normalizations the source integral is $n^{-kj}$ times
the target integral. Indeed the two evaluations above have the same $c$,
and `abelTransform_radialSource_powers` applies because
$\log |a^n|=n\log |a|$. No division by $c$ is needed.

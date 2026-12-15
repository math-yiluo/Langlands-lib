# Density of a real height

Let $G$ be a second countable topological group with its Borel structure and
an s-finite left Haar measure $\mu$. Suppose that $H:G\to\mathbb R$ and
$a:\mathbb R\to G$ are continuous and $H(a(u)g)=u+H(g)$. For a compactly
supported continuous complex function $f$, `kpHeightDensity` gives an explicit
density for the image of $f\,d\mu$ under $H$. This construction is useful for
a logarithmic Iwasawa height with a diagonal family of shifts.

Take a normalized smooth bump $w$ on the real line. The density is
$$D(t)=\int_G w(t-H(g)) f(a(t-H(g))g)\,d\mu(g).$$
It vanishes outside $H(S)$ whenever $S$ contains the support of $f$.
For locally compact $G$, `continuous_kpHeightDensity` proves joint continuity
in $t$ and a first countable locally compact parameter for continuous families
with a common compact support bound $S$. The group integral can be restricted
to the compact set $a(\operatorname{tsupp}w)^{-1} S$.

The internal identity `integral_kpHeightDensity_mul` tests $D$ against any
continuous complex weight $\psi$. Fubini and the translation $u=t-H(g)$ give
the integrand $w(u) f(a(u)g)\psi(H(a(u)g))$. Its support is bounded by the
product of the bump support and the compact set above. Pulling back by the
homeomorphism $(t,g)\mapsto(t-H(g),g)$ also gives compact support before
substitution. Left invariance of $\mu$ and normalization of $w$ reduce the
integral to $\int_G f(g)\psi(H(g))\,d\mu(g)$.

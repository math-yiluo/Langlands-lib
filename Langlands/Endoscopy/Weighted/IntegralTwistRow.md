# Jordan factors at an integral twist

In *À propos du lemme fondamental pondéré tordu*, §5.4, pp. 152–154,
Waldspurger parametrizes matching classes by twists of the prime-to-$p$
point and rational Lie classes at each twist. `IntegralTwistRow` describes
the ambient decomposition of one such point when the twisted torsion
point has been chosen in the integral coset. The Lie representative
need only be in the transported rational class. Its exponential need
not be integral.

Write $j$ for extension of rational points, $N$ for the geometric neutral
centralizer of the base $\eta$, and $y$ for a twist. In the right
conjugation convention of `TwistedSpace` the new base is
$\xi=B.\mathrm{conj}(y^{-1},\eta)$. The structure keeps the integral
coordinate $k$ relative to the origin and the rational group point $u$
with $j(u)=\exp(x)$ in $yNy^{-1}$. Its `jordan` field is the decomposition
of the actual image of $\exp(x)\xi$ in the ambient twisted space, with
finite order tested by the specified realization of that space.

`exists_of_row` uses $x=y\cdot(n\cdot x_0)$ for $n\in N$ to put $x$
in the exponential domain. Galois equivariance and rationality of $x$
allow the exponential to descend. Equivariance for conjugation places it
in $yNy^{-1}$ since $\exp(x_0)\in N$. The connected fixed subgroup
equation gives $N\subset Z(\eta)$, so $j(u)$ commutes with $\xi$.
The rational Levi chart carries both actions to the ambient space. The
two power tests of `DiagramRowRealization` give prime-to-$p$ order and
topological unipotence there.

The lemma `unit` uses the exact intersection of the integral Levi subgroup
with the ambient level and the origin equation to show that the image
of $\xi$ belongs to the ambient hyperspecial coset.

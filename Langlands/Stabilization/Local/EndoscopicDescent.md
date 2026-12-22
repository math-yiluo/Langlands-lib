# Constant terms at relevant Levi subgroups

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2,
VIII.3.3 (i), pp. 962–963, refers to the argument in vol. 1, II.1.14 (i),
pp. 234–238, with VIII.1.6 supplying the ordinary descent. This statement
expresses that argument on the orbital quotients of `EndoscopicFamily`.

Let `F` be the family for $\tilde G,M'$, and `R L` the family for $\tilde L,R'$.
The input class `x` lies in $I(\tilde G,\omega)$ and `r L` takes its ordinary
constant term. The output map `p` takes the stable constant term from $M'$ to
$R'$. `S` and `T` are subtraction systems over the two bottom Levis. `P`
gives the descent coordinates inside the endoscopic groups and `Q` those
of the original triple. `c` takes ordinary constant terms in the systems.
The inputs `P.Reindex`, lower stability on contributing proper terms and
descent of `base` are those of `StableSystem.Coordinates.StableDescentStatement`.
The relevant conclusion is

$$
p\,{}^c\theta_{\tilde M}^{\tilde G,\mathcal E}(M',x)
=\sum_L d_{\tilde R}^{\tilde G}(\tilde M,\tilde L)
{}^c\theta_{\tilde R}^{\tilde L,\mathcal E}(R',r_Lx).
$$

`Fibres` records the separate geometric input from II.1.14 (2)–(5). It
groups pairs of ambient parameter and endoscopic Levi by an original Levi
and a projected elliptic parameter. Pairs sent to `none` must have zero
weight. Each nonempty fibre identifies the group and the stable projection
of the restricted ordinary input with the transfer after taking the ordinary
constant term. The grouped weight may vanish also on an empty fibre.

`CentreSquare` holds the two factorizations of $p_1$ on p. 237. Starting
from the fixed centre quotient of $\widehat M$ by that of $\widehat G$,
`f` passes to the corresponding endoscopic quotient, then `g` to the
quotient for $R',L'$. The other path passes by `p₂` to the fixed centre
quotient for $\widehat R,\widehat L$ and then by `q` to the same endpoint.
`Realizes` identifies the two elliptic factors, the correction to the
ordinary descent coefficient and the fibre cardinality with their respective
kernel formulas. In particular the combined identity (6) is a consequence,
not a hypothesis. The statement uses these data and does not construct
the underlying Levi correspondence, the centre maps or the transfer of
constant terms. Lower stable descent to the quotient is required at every
listed target of `R L`. The principal case is separate and needs only
ordinary descent of the projected row, even at the ambient group.

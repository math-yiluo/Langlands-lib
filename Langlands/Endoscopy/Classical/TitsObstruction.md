# A connected Weyl class that moves the extended Levi in split dimension four

`Langlands.Endoscopy.ClassicalTits.Four.ObstructionStatement` is a consequence
of using the extension of the Levi in AGIKMS §1.2, pp. 16–17, together with
the Weyl set defined by the **connected** Levis in §1.7, pp. 23–24. It records
why transporting a representation of the full Levi by conjugation calls for a
compatibility test in this setting.

In the rational model `EvenOrthogonal.full 1 1` use the standard flag with
only the line cut, and choose the splitting root $1$. Write $s$ for this flag,
$M^\circ$ for `s.connectedM`, $M$ for `s.levi`, and $\epsilon$ for the
reflection of the binary plane. The connected Levi is the diagonal torus.
The extended Levi of this flag has a residual orthogonal plane and contains
$\epsilon$. In split coordinates $\epsilon$ exchanges the middle two axes.
`coord` uses `EvenOrthogonal.position` to put the four indices in A.3 order.

The level $(1,0)$ has no positive Levi coroots. The statement requires it to
be standard and the unsigned interchange of the two hyperbolic pairs to be
relative, but to fail `FullRelative` because it moves the last index.

`Fails F` gives the group formulation. For every characteristic-zero field
$F$, the statement asserts the torus identification and membership of
$\epsilon$ above and the existence of a special orthogonal element $g$ with
split matrix the prescribed interchange matrix of `TitsMatrix`. The element
normalizes $M^\circ$, but every $gm$ for $m\in M^\circ$ conjugates $\epsilon$
outside $M$. Indeed the interchange moves the exchange of the middle axes to
the outer pair, and multiplication by a diagonal element cannot change which
axes are exchanged. Thus no choice in this Weyl class transports $M$ onto
itself. The statement also requires $g^2\in M^\circ$ to commute with all of
$M$ and $g^4=1$. This illustrates why full centrality of the discrepancy can
still hold when the class does not yield a lift between the full Levis.

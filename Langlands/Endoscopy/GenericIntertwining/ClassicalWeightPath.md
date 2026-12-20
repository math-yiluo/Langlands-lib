# Weight paths on classical Levi lattices

`ClassicalWeightPathStatement` constructs the lattice data used to group
the coroots of the lift discrepancy in AGIKMS, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Appendix A.6, proof of Lemma A.6.1, pp. 153–155
(`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`).

Fix a classical kind and a coordinate lattice $T=\mathbb Z^n$ in
`ClassicalTits`. For three standard Levi data $L,M,N$ take two signed
actions $a,b$ satisfying `Relative` from $L$ to $M$ and from $M$ to $N$.
This condition transports the positive absolute Levi systems and
commutes with the diagram actions. The assertion concerns connected
Levi lattices. In type D either parity is allowed. Using an action on a
full disconnected Levi additionally requires the corresponding full
Levi compatibility.

Let $X_L$ be `L.splitCenter`, the lattice fixed by the diagram action and
orthogonal to the positive Levi coroots. For an absolute coroot $\alpha$
write $r_L(\alpha)$ for the function $y\mapsto\alpha\cdot y$ on $X_L$,
extended by zero to $T$. This common ambient group of integer-valued
functions allows us to compare restrictions at different Levis. It
records evaluations on the entire integral lattice. In particular it
distinguishes a nonzero weight from twice that weight.

The theorem produces a path in `LiftScalar` with the three positive sets
of nonzero restrictions. Each signed action carries the source split
lattice onto the target one in the sense of `Transport.center`. The
corresponding action $u$ on test functions satisfies
$(uf)(ay)=f(y)$ and $r_M(a\alpha)=u(r_L(\alpha))$, and similarly for
$b$. The returning weight set of this path is the image under $r_L$ of
$D$, the absolute coroots with signs $+,-,+$. Each returning weight has
the same fibre in $D$ as in the entire positive system. There exist
$x\in X_L$ and a function $c$ to $X_L$ with
\[
 x=\sum_{\alpha\in D}\alpha,\qquad
 c(\beta)=\sum_{\alpha\in D,\ r_L(\alpha)=\beta}\alpha
 \quad(\beta\text{ returning}),
\]
after inclusion into $T$. The first sum is `ClassicalTits.defect`.
These identities concern the lattice before evaluation at $-1$. The
realization of weight spaces inside a dual Lie algebra and the central
action on an inducing representation are separate questions.

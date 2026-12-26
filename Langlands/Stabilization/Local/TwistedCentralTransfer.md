# Transfer after averaging on compatible central extensions

This is a descent lemma for the proper terms in Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VIII.2.2,
pp. 957–959, and VIII.2.5, pp. 960–961. We work in compatible charts
where the same center can be averaged on both sides. The character
projection is the one in vol. 1, II.1.10(4), p. 214.

Let \(e\) be a `LocalWeightedDatum` for the upper source of a
[central tower](TwistedCentral.md) at \(g\). This includes a matrix
endoscopic datum and a transfer \(T_e\) satisfying `LocalMatching` on
the specified regular rows. Write \(Q=e.Y\) for its target with
auxiliary extension. Write \(Z\) for the target used after averaging.

`TargetAverage` assumes a topological group isomorphism \(h\) of the
upper rational points of \(Z\) with those of \(Q\), intertwining the
twists. The two projections commute with \(h\) and a continuous
surjective group map from the lower points of \(Q\) to those of \(Z\).
The tower center maps continuously into the auxiliary center of \(Z\)
by \(i\), pulling its character back to \(\chi\). The image after
inclusion, \(h\) and projection to the lower group of \(Q\) parametrizes
the kernel of the lower map bijectively. We assume that the convergent
average
\[
 P' u(x)=\int u\bigl(h(i(z)x)\bigr)\chi(z)\,dz
\]
defines a linear map of the specified character test spaces. The
inclusion of the center is implicit in this formula.

The additional inputs from local endoscopic transfer are the following.
On the [individual auxiliary orbital forms](TwistedCentralStable.md)
use finite matching rows \(m_j\) indexed by a set of regular points of
the target that determines stable classes. With \(P_g\) the tower
projection, assume the compatibility on upper transfer pairs
\[
 [u]_{Q,\mathrm{st}}=T_e([f])
 \quad\Longrightarrow\quad
 SO_j(P'u)=m_j(P_g f)
\]
for every selected row. This is a hypothesis about the orbital
integrals of averaged tests. The lemma does not construct compatible
extensions or prove the transfer-factor identity.

`TwistedCentralTransferStatement` asserts existence of matching tests
and uniqueness of the transfer on the resulting ordinary and stable
quotients. A linear map \(T\) between these quotients is the transfer
exactly when \(T([P_g f])=[P'u]_{Z,\mathrm{st}}\) for every upper
transfer pair. In particular this value is independent of the compact
lift on the source and the representative on the target.

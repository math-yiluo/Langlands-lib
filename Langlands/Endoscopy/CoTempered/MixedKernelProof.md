# Restriction of the normalized twist in the mixed exact sequence

`Langlands.Endoscopy.CoTempered.mixedKernel` proves
[`MixedKernelStatement`](MixedKernel.md). For the given short exact sequence
of admissible representations
\[
0\longrightarrow \delta\xrightarrow{j} I\xrightarrow{q}\pi\longrightarrow 0,
\]
the Whittaker twists \(S\) on \(\delta\) and \(T\) on \(I\) satisfy
\(Tj=jS\). Thus the twisted distribution of the middle term is the sum of
those of the kernel and quotient, with the given Arthur action \(A\) on
\(\pi\).

## The restricted functional

Write \(\Omega_i\) for the nonzero functional fixed by \(T\), and put
\(\ell=\Omega_i\circ j\) using `Whittaker.functionalsComap`. If \(\ell=0\),
then `Whittaker.functionalsComap_range_eq_ker` gives a functional \(m\) on
\(\pi\) with the same character and \(\Omega_i=m\circ q\). By hypothesis
\(m=0\), contradicting the nonvanishing of \(\Omega_i\). Hence \(\ell\ne0\).
The spanning hypothesis on the kernel gives \(\ell=c\Omega_d\), so
\(\Omega_d S=\Omega_d\) implies \(\ell S=\ell\).

## Identifying the action

Arthur descent applied to \(q\) gives \(qT=Aq\). In particular,
\(qTjx=0\), so exactness gives a vector \(y\) with \(jy=Tjx\).
To identify \(y\), use the coefficient map
\(v\mapsto (g\mapsto\ell(\delta(g)v))\). It is injective because
`Whittaker.modelEquiv` identifies the irreducible representation \(\delta\)
with the image of this map for the nonzero functional \(\ell\).

Every \(g\) has the form \(\theta(a)\). Intertwining by \(j\) and the two
normalization equations give
\[
\begin{aligned}
\ell(\delta(\theta(a))y)
  &=\Omega_i(I(\theta(a))Tjx)\\
  &=\Omega_i(T I(a)jx)=\ell(\delta(a)x)\\
  &=\ell(S\delta(a)x)=\ell(\delta(\theta(a))Sx).
\end{aligned}
\]
Thus \(y=Sx\), proving \(Tjx=jSx\). With this identity and \(qT=Aq\),
`BaseChange.twistedDistribution_shortExact` gives
\[
D_\mu(I,T)=D_\mu(\delta,S)+D_\mu(\pi,A)
\]
for the common left invariant measure finite on compact sets. This argument
requires no splitting of the sequence.

## Application

The mixed sequence occurs in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, proof of Lemma 7.6.1, p. 133. Compare the exact sequence
and the length-two block identity in the proof of Proposition 4.5.2,
pp. 94–96. The theorem isolates the normalization and additivity step.
It assumes the sequence, the conditions on the functional spaces, the twists
and quotient descent. The subsequent endoscopic transfers lie outside its
scope.

The PDF has literature ID `agikms-2410-13504-v3-pdf` and SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

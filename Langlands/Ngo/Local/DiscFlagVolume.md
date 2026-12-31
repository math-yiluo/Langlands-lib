# A volume bound for lattices over the disc

`Langlands.Ngo.Local.DiscFlagVolumeStatement` is a linear algebra
estimate motivated by the fixed flag dimension bound in Ngô, *Le lemme
fondamental pour les algèbres de Lie*, §3.7, pp. 46–47. It extends the
two-kernel determinant argument of `DiscKernelPairingStatement` to a
change of lattices. The estimate is internal to this approach.

Let $O=k[[t]]$ for any field $k$. Suppose $A,P,Q$ are square matrices
of size $n=r+2N$ over $O$ and $A$ has rank $2N$. Let $h,c,s$ be
nonnegative integers. Suppose that

* $t^{2s}\det Q\det P$ divides $t^{2(hn+N)}$,
* $QAP$ is entrywise divisible by $t^{2h+1}$, and
* whenever $V,W$ are $n\times r$ matrices over $O$ with $APV=0$ and
  $W^tQA=0$, the matrix $W^tQPV$ is $t^{2h}D$ for some integral $D$
  whose reduction has rank at most $r-c$, in the sense that its rank
  plus $c$ is at most $r$.

Then the coefficient of $Z^r$ in $\det(ZI-A)$ is divisible by
$t^{c+2s}$.

Here $P$ and $Q$ describe bases of a column lattice and a row lattice
scaled by $t^h$ to clear denominators. The first condition bounds the
sum of their determinant orders before scaling by $2N-2s$. The second
requires their pairing through $A$ before scaling to take values in
$tO$. The third controls their ordinary pairing on the two kernels.
The exponent is chosen so that an order of $2\delta+c$ for the
coefficient would give $s\le\delta$, as in the fixed flag dimension
problem. The statement does not construct lattices from a family of
flags.

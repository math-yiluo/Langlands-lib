# Reducing the local Fourier criterion by induction on dimension

`conicGermReduction` proves `ConicGermReductionStatement`. It derives
`ConicGermDensityStatement` assuming `ConicHoweStatement`,
`ConicDescentStatement` and `ConeExtensionStatement`. These three analytic
results enter as hypotheses. The proof combines the eventual-kernel
argument of `Tempered.HoweGermProof` with the Fourier scaling formula of
`UnitConjugation.FourierDilationDensity` and the two conclusions of cone
extension.

Fix the field and character. Use strong induction on $m=\dim_F Y$ for
`ConicGerm.Criterion` on all algebras of that dimension, so the induction
hypothesis applies to every smaller algebra in descent. The zero-dimensional
case is `ConicGerm.zero_dim`.

## Constructing global distributions

Choose a field unit $t$ with powers tending to zero using a compatible
nontrivial norm. Put $p=t^2$, write $A$ for `pairingFourierSB` and let
$B f(y)=f(p^{-1}y)$. For the distribution $D$ in the local criterion use

$$
P_n=D\circ B^n,\qquad R_n=P_n\circ A.
$$

`ConicGerm.levels` gives `InnerLevels` for $R_n$. `ConicTestVanishing`
with the scale $p$ and sequence $p^n$ gives `Tempered.ConicVanishing`.
Apply the Howe hypothesis. Its first conclusion puts $A f$ in the eventual
kernel $E$ of $P_n$ whenever $f$ vanishes on the triple cone. Thus for
every $v\in V=E^\perp$ the Fourier distribution $v\circ A$ is supported
on the cone, in the sense of killing all such tests. `ConicGerm.symmetries`
gives global inner covariance for both $v$ and $v\circ A$.

The second Howe conclusion gives a level $L$ such that the restrictions
of $R_n$ eventually lie in one finite-dimensional space. In `restrict_match`
apply `ConicRestriction` with $J$ the restriction of $A$ to $L$-invariant
tests. Its image contains all tests supported in an open neighborhood $U$
of zero by `localRange`. Each test has compact support, so its $B$-iterates
are eventually in this image. Consequently `finite_tail` gives finite
dimension of $V$ and `match_tail` gives $d\in V$ agreeing with some $P_n$
on the image of $J$. If $d$ has a density near zero, `transfer` with
$s=p^n$ and the agreement on tests supported in $U$ proves the required
local density of $D$.

## Dilation on the annihilator

Apply the descent hypothesis with the dimension induction hypothesis to
each $v\in V$. If the centre is nonzero this gives the density of $d$ at
zero immediately. For zero centre it gives density of each $v$ at every
point off the cone. The shift $P_n B=P_{n+1}$ preserves the eventual
kernel under $B$, so $T v=v\circ B$ sends $V$ into $V$.

Set $q=|\operatorname{dilationRadius}(t)|$ and $r=q^m$. Apply `spectral_le`
to $V$ and the subspace `regularDistributions` of distributions having
a density at every point. For $|c|\leq r$, the first conclusion of cone
extension gives such density for $v$ provided that $(T-c)v$ has it. This
uses exactly the density off the cone obtained from descent.

For $|c|>r$ suppose $Tv=cv$. In particular $c\ne0$. The Haar convention
in `pairingFourierSB_scalarDilation` gives

$$
A B=a B^{-1} A,\qquad a=(\operatorname{dilationRadius}(t)^2)^m.
$$

Since $v B^{-1}=c^{-1}v$, the distribution $Q=v\circ A$ satisfies
$Q B=(a/c)Q$. The calculation in `dual_step` gives $|a|=r^2$ and
$|a/c|\leq r$. Now apply the second conclusion of cone extension to $Q$,
using its cone support and global covariance. It gives $Q=0$, so $v=0$
by surjectivity of $A$. These two cases suffice for `spectral_le` by the
generalized eigenspace decomposition over $\mathbb C$. In particular the
matching distribution $d$ has a density at zero, completing the induction.

# Approximating a Whittaker character by compact types

`Langlands.Endoscopy.Generic.CompactApproximationStatement` concerns a
smooth complex representation $ρ$ of a locally compact, Hausdorff,
totally disconnected group $G$ with a regular left Haar measure $μ$.
It is a sufficient criterion for a compact approximation of the
functionals transforming by a character $χ$ on a subgroup $U$.

For each $n$ take a compact open subgroup $K_n$ with character $η_n$
and a Schwartz–Bruhat test $f_n$ which equals $η_n^{-1}/μ(K_n)$ there
and vanishes elsewhere. Write $P_n=ρ(f_n)$, and write $W_n$ for the
$η_n$-eigenspace. The hypotheses are independent of $ρ$.

* Each $u\in U$ eventually lies in $K_n$ with $η_n(u)=χ(u)$. For any
  open subgroup $H$, every element of $K_n$ at sufficiently high levels
  admits a factorization $uh$ with $u\in U$, $h\in H$ and
  $η_n(uh)=χ(u)$.
* For sufficiently large $n$ and all $n\le m\le l$, each element of
  $K_m$ is a product $uh$ with $u\in K_l$, $h\in K_n$ and
  $η_m(uh)=η_l(u)η_n(h)$.
* For sufficiently large $n$, $f_n*(f_{n+1}*f_n)$ is a nonzero scalar
  multiple of $f_n$, with convolution taken for $μ$.

The conclusion says that $P_n$ maps into $W_n$ and fixes it. At
sufficiently high levels the Whittaker functionals separate $W_n$.
For each fixed $v$, eventually every such functional has the same
value on $P_nv$ and $v$.

This is a derived form of the compact approximation argument motivating
Varma, *On descent and the generic packet conjecture*, §5.1.5–6,
pp. 137–138, notably (5.6) and assertion (II). For the regular case one
thinks of the compact types after conjugation by $t^{-n}$, so their
unipotent parts approach $U$. The factorization and convolution
conditions provide explicit sufficient hypotheses for separation.
The statement neither constructs the sequence from a lattice nor proves
those conditions for a particular reductive group.

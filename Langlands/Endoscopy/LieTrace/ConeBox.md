# Compact open boxes for transverse dilation

`Cone.box` combines the comparison of transformations in `ConeAverage` with the annular extension lemma in `ConeSeries`. The chart is a homeomorphism $\varphi:P\times W\to Y$ transporting a measure $\nu$ to additive Haar measure $\mu$. Write $C(p,w)=(p,Hw)$ and $e=\varphi C\varphi^{-1}$.

## Uniform contraction

`diagonal` constructs arbitrarily small compact clopen neighborhoods $V$ of zero in a finite-dimensional space $W$ when the linear equivalence $H$ has an eigenbasis with eigenvalues $d_i$ satisfying $\|d_i\|<1$. In basis coordinates take a closed ball of positive radius $r$ in the maximum norm. The coordinate formulas show $HV\subset V$, and for $w\in V$ the $i$th coordinate of $H^n w$ has norm at most $\|d_i\|^n r$. Finiteness of the basis gives a single threshold after which $H^n V$ lies in any prescribed neighborhood of zero.

For such $V$ and a compact open neighborhood $U$ of zero in $P$, `stable` proves that every test $f$ satisfies

$$f(e^n\varphi(p,w))=f(\varphi(p,H^n w))=f(\varphi(p,0))$$

for all sufficiently large $n$, uniformly over $U\times V$. Indeed $f\circ\varphi$ is invariant under all sufficiently small translations, including those by $(0,H^n w)$ for these $n$.

## Transferring the equation

Suppose $(C^{-1})_*\nu=b\nu$ with $b>0$. Conjugation gives $(e^{-1})_*\mu=b\mu$, so $e$ preserves null sets under preimage for either reference measure $\rho=\mu$ or $\rho=0$. Assume $(A^{-1})_*\mu=a\mu$ with $a>0$ and

$$D(f\circ A^{-1})=s\big(E(f)+cD(f)\big).$$

`Related D` records that two points are images of the same point under two isometries preserving the distribution. Suppose near zero that $A\varphi(p,w)$ and $\varphi(p,Hw)$ are related, and that $D$ has a local density relative to $\rho$ at $\varphi(p,w)$ whenever $w\ne 0$ there. Choose the box small enough for both conditions. On tests supported in $K=\varphi(U\times V)$, `compare` gives

$$D(f\circ e^{-1})=B\big(E(f)+cD(f)\big),\qquad aB=bs.$$

We have $eK\subset K$. Since $H0=0$, every point of $K\setminus eK$ has nonzero transverse coordinate. If $E$ has local densities everywhere and $|Bc|<1$, `extend` with this annulus and the stabilization formula gives a local density for $D$ at $\varphi(0)$.

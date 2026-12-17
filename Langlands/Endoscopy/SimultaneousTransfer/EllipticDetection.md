# Detecting the cuspidal kernel by elliptic inversion

`Langlands.Endoscopy.SimultaneousTransfer.ellipticDetection` proves
[`EllipticDetectionStatement`](Elliptic.md#detection). Given a diagram $D$,
rows $m$ and a transfer $T$ satisfying `D.Transfers m T`, the hypothesis
`D.EllipticInversion m` implies that $\ker T\cap D.\mathrm{cuspidal}=0$.

Let $x$ be a cuspidal class with $Tx=0$. By surjectivity of the quotient
map `D.source.classOf`, choose a source test $f$ with $[f]=x$. For each
$j=(e,\delta)$ in `D.Regular m`, write $R_j$ for `regularRow` and $S_j$
for `regularEval`. The transfer equation at $\delta$ for the $e$-component
gives

$$
R_j(f)=S_j(T[f])=S_j(0)=0,
$$

since the stable evaluation at $\delta$ is linear.

Take the detecting set $S$ given by `EllipticInversion.exists_detecting`.
For each $i\in S$ the supplied inverse formula expresses the source orbital
form $O_i$ using finitely supported coefficients $c_i$. Thus

$$
O_i(f)=\sum_{j\in\operatorname{supp}(c_i)} c_i(j)R_j(f)=0
$$

term by term. The detection property of $S$ now applies because $[f]$ is
cuspidal, giving $x=[f]=0$. Only this last step uses cuspidality. The
argument assumes the inverse formulas and needs no finiteness of $S$.

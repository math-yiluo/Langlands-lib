# Trace duality and lifting for weight filtrations

`Langlands.Endoscopy.Tempered.WeightFiltrationStatement` concerns square
matrices $h,x$ over a field of characteristic zero. The vector space is
spanned by the eigenspaces $W_i$ of $h$ with integer eigenvalues $i$.
Write $W_{\ge a}=\sum_{i\ge a}W_i$. The subspace `weightMaps W k` consists
of matrices sending each $W_{\ge a}$ into $W_{\ge a+k}$.

Let $L$ be a matrix subspace stable under $[h,-]$ on which the trace of
the product is nondegenerate. Assume that for every $d>0$ each $z\in L$
with $[h,z]=dz$ equals $[x,y]$ for some $y\in L$ with $[h,y]=(d-2)y$.
Set $L_k=L\cap\texttt{weightMaps}\ W\ k$.

* For every integer $k$, the annihilator of $L_{1-k}$ inside $L$ under
  the trace pairing equals $L_k$.
* For $k>0$ each $z\in L_k$ equals $[x,y]$ for some $y\in L_{k-2}$.

These are consequences of the homogeneous decomposition for $[h,-]$.
They provide the trace radicals and infinitesimal lifting needed to
study convergence for the lower nilpotent terms in the setting of Atobe,
Gan, Ichino, Kaletha, Mínguez and Shin,
[arXiv:2410.13504v3](https://arxiv.org/abs/2410.13504v3), Appendix D.4,
pp. 188–189.

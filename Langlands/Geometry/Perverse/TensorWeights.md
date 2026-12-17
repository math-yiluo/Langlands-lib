# Tensor products and internal Hom with weight bounds

Let $X$ be a separated scheme of finite type over a finite field $k$ of
cardinality $q$. Let $K,M$ be bounded constructible Weil complexes with
coefficients in $\overline{\mathbf Q}_\ell$, where $\ell$ is invertible in
$k$. Fix an embedding $\iota$ into $\mathbf C$ and use the mixed weight
bounds of [WeilWeights](WeilWeights.md), with the lower bound defined by
Verdier duality.

`Langlands.Geometry.Perverse.TensorWeightsStatement` assumes that $K$ has
weights at most $v$. It uses the operations of [WeilTensor](WeilTensor.md)
to give two implications for real $v,w$.

* If $M$ has weights at most $w$, then $K\otimes^L M$ has weights at most
  $v+w$.
* If $M$ has weights at least $w$, then $R\mathcal Hom(K,M)$ has weights
  at least $w-v$. For every integer $i$, the eigenvalues $\alpha$ of
  geometric Frobenius on $H^i(\bar X,R\mathcal Hom(K,M))$ satisfy
  $|\iota(\alpha)|\ge q^{(w-v+i)/2}$. If $v<w+i$, the only fixed vector
  in this group is zero.

The tensor and internal Hom assertions follow the estimates of BBD,
*Faisceaux pervers* (1982), §5.1.14, printed pp. 128–129. Applying the
[cohomological bound](CohomologyWeights.md) gives the weight argument
underlying §5.1.15. The assertion here concerns cohomology of internal
Hom. It does not include an identification with morphisms of geometric
complexes or a descent assertion about those morphisms.

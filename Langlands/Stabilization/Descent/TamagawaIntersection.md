# The intersection with the connected fixed dual torus

`Langlands.Stabilization.Descent.TamagawaIntersectionStatement` gives the
relative index in Mœglin–Waldspurger, *Stabilisation de la formule des traces
tordue*, vol. 2, VII.7.14, pp. 913–914. Its component calculation is derived
from Kottwitz–Shelstad, *Foundations of twisted endoscopy*, Astérisque 255,
pp. 100–101, calculation of (6.4.14). The formulation uses exponential maps
to express the relationship between components and coinvariants.

For a torus resolution `R` over a number field, put $A=$ `ambientX R` and
$P=X^*(R.T)$. The inclusion $A\hookrightarrow P$ comes from the invariant
kernel of restriction to `R.Tsc`. Write $f=$ `fullRestriction R`, the map
induced by passing to $P/\operatorname{im}(R.v)^*$ and taking invariants.
Assume $A$ is finite free, $\theta$ is an automorphism of $A$ and $f$ is
injective on $A^\theta$. Write $d=1-\theta^{-1}$ on $A$.

## Exponential data

`Tamagawa.TwistExponential` describes a diagram of topological abelian
groups in additive notation. The intended $S$ and $T$ are
$Z(\widehat G)^{\Gamma_F,0}$ and $\widehat T$, respectively. The hypotheses are

* continuous open surjections $p:U\to S$ and $q:V\to T$ from real normed
  spaces, with discrete kernels identified with $A$ and $P$ via $u$ and $v$,
* an embedding $\sigma:S\to T$ lifted by a continuous real linear map
  $L:U\to V$ inducing the given inclusion on periods,
* continuous real linear differences $\delta$ and $\varepsilon$ on $U,V$
  intertwined by $L$, with $\delta u=ud$ and $q\varepsilon=Eq$ for an
  endomorphism $E$ of $T$,
* $\varepsilon(\ker q)=v(\operatorname{im}(R.v)^*)$. This records the image
  on periods when `R.v` maps the torus onto the image of the difference
  operator. Inversion of the twisting automorphism preserves this image.

In the intended application the differences come from $1-\widehat\theta^{-1}$.
Constructing the diagram for a given reductive group and verifying injectivity
on the fixed lattice are separate geometric inputs.

## Index formula

`neutralIn` views the connected component of zero of a subgroup in the
ambient group. Set $Z=\sigma^{-1}((\ker E)^0)$, so that in the application
$Z$ identifies with $\widehat T^{\widehat\theta,0}\cap
Z(\widehat G)^{\Gamma_F,0}$. The statement gives

$$
k=|\pi_0(Z)|=[\ker f:dA]>0,\qquad
[f(A):f(A^\theta)]=\frac{\texttt{splitDet}(\theta)}{k}.
$$

The component order is a natural cardinal. Its strict positivity includes
finiteness. The first equality counts the kernel on coinvariants via the
logarithms of $Z$. Combining it with `TamagawaTwistStatement` supplies the
relative index used in `TamagawaIndexStatement`.

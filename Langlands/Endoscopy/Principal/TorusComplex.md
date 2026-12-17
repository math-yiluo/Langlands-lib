# Representatives for the two complexes in principal transfer

`Langlands.Endoscopy.Principal.TorusComplex` records the portion of
hypercohomology used for the dependence of the absolute transfer factor on
an L-embedding. The input consists of commutative groups of points with
explicit group actions by automorphisms and an equivariant differential
$d:A\to B$. Put $A$ in degree zero and $B$ in degree one.

For $x=(a,b)$ of total degree one, `IsCycle` requires regularity of $a$ and

$$
a_{\sigma\tau}=a_\sigma\,\sigma(a_\tau),\qquad
d(a_\sigma)=b^{-1}\sigma(b).
$$

Here regularity refers to the cochain, meaning local constancy on the Galois
side and continuity on the Weil side. The boundary of $u\in A$ is
$((u^{-1}\sigma(u))_\sigma,d(u))$. This is the multiplicative version of
the kernel and image description on p. 129 of [KS]. The general structure
leaves the regularity predicate open to accommodate both choices.

`twisted` uses $d(x)=\pi(x\,\theta(x)^{-1})$. In [A] the two instances of
$\pi$ are the map from $T_{\rm sc}$ to $T$ on geometric points and the map
from $\widehat T$ to $\widehat T_{\rm ad}$ on complex points. A `Map`
commutes with both actions and the differential, and preserves the given
cochain regularity. `Map.cycle` applies the homomorphisms to the two
identities above. `Map.boundary` uses the same squares on the boundary
formula. In particular the following constructions act on representatives
of classes.

* `projection` maps to `points`, the complex $[1\to D]$, via the trivial
  map in degree zero and a supplied quotient map annihilating $d$ in degree
  one.
* `inclusion` maps `parameters`, the complex $[Z(\widehat G)\to1]$, into
  the dual complex via a supplied map into $\ker d$ in degree zero and the
  trivial map in degree one. Injectivity of this map is unnecessary for the
  construction of a complex morphism.

`Pairing` expresses a bilinear $\mathbb C^\times$-valued pairing on cycle
representatives invariant under both changes by boundaries. Its laws apply
only when all arguments are cycles. This accommodates the abstract
regularity predicate without imposing bilinearity off cycles. `Natural`
is the equality $P(x,i_* y)=Q(p_* x,y)$ for every cycle on either side of
this comparison. In the application $p$ is the projection and $i$ its
dual. Identifying a pair of maps as dual, providing the arithmetic pairing
of [KS, (A.3.12)], proving naturality and normalizing the torus pairing
are separate mathematical inputs.

## Sources

* [A] Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
  Appendix E.5, pp. 201–202, the two complexes and the projection argument.
  `agikms-2410-13504-v3-pdf`, SHA-256
  `7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.
* [KS] Kottwitz and Shelstad, *Foundations of twisted endoscopy*, Astérisque
  255 (1999), §5.3 p. 63 and Appendix A, pp. 121–122, 129, 137–138,
  especially (A.3.12)–(A.3.14).
  `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256
  `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`.

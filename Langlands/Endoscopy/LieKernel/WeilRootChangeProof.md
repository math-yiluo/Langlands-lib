# Change of the Lie algebra Weil index by symmetric root orbits

`Langlands.Endoscopy.LieKernel.weilRootChange` proves `WeilRootChangeStatement` for a connected reductive group over a characteristic-zero nonarchimedean local field $F$, with algebraic closure $K$. The argument works in the common universe of the statement. It uses the positive half phase $v\mapsto\psi(B(v,v)/2)$ throughout.

## Centralizer and root values

Write $B$ and $B'$ for the two invariant pairings and put $C(v,w)=B(v,\tau w)$. The character identity gives the same half phase for $(\psi',B')$ and $(\psi,C)$ by scaling the first variable by $1/2$. `PairingCentroid` proves that $C$ is again an invariant pairing. Differentiating the invariance of both pairings gives
$$
[x,\tau v]=\tau[x,v]=[\tau x,v].
$$
In particular $\tau x$ centralizes $x$. Regularity supplies a maximal torus representing the centralizer. By `RegularCartan.mem_range_iff_lie_eq_zero`, every vector centralizing $x$ lifts to its Lie algebra. Applying this to $x$ gives a `RegularChart`. In any such chart with torus vector $t$ over $x$, the same lemma lifts $\tau x$ to a vector $t'$.

`RootSplitting` pulls the split weight decomposition back to the scalar extension of the rational Lie algebra. On a root space the actions of $x$ and $\tau x$ have eigenvalues $d_\alpha(t)$ and $d_\alpha(t')$, the dual-number coefficients in the statement. The first is nonzero by the regular centralizer theorem. Projecting the bracket identity onto that root space gives
$$
  (\tau v)_\alpha = \frac{d_\alpha(t')}{d_\alpha(t)}v_\alpha.
$$
Surjectivity of $\tau$ and the existence of a nonzero projected rational vector force the numerator to be nonzero as well. `Splitting.datum` uses Galois equivariance of these projections and negation of the differential to produce both $a$-data. The zero weight space on rational vectors is exactly $\operatorname{Cartan}(G,x)$ by `Splitting.cartan_iff`.

## The index calculation

Skew invariance for $B$ and $C$ implies that only opposite weights can pair. `RootProduct` applies the orthogonal product formula to the Cartan, the asymmetric orbits taken together, and the individual symmetric orbits. Both Cartan restrictions are nondegenerate, so their indices have absolute value one. Scaling one side of each asymmetric pair by the root ratio identifies the two quadratic forms on that piece.

For a symmetric orbit, `RootOrbit` identifies the rational piece with the root field. Negation induces its involution over the field of the unordered root pair. Under this identification `RootNormChange` expresses the two diagonal forms as the same linear functional applied to the quadratic norm and to that norm multiplied by $a'_\alpha/a_\alpha$. The norm-form comparison, transported to the given universe by `NormFormShrink`, gives $+1$ when the ratio is a norm and $-1$ otherwise. The norm condition agrees with `IsRootNorm` at the chosen orbit representative. Cross multiplication of the two product formulas gives the stated identity, and `halfPhase_twist` converts the full and Cartan indices of $C$ back to those of the second kernel.

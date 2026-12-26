# Restricting the geometric graph to a maximal torus: the proof

`diagramToralExp` proves `DiagramToralExpStatement` from
[DiagramToralExp](DiagramToralExp.md). Let $G$ be connected reductive over
$F$, let $i:T\to G$ be a maximal torus, let $K$ be the separable closure of
$F$, and suppose `DiagramExpPair G (di X) g` holds for $X\in\mathfrak t(K)$
and $g\in G(K)$. The proof builds the torus point directly from the scalar
exponentials of the character differentials $d\chi(X)$. It then compares
this point with $g$ in a faithful representation of $G$. It does not pass
through the centralizer of $X$.

The field $K$ carries the normed structure
`LocalGalois.Separable.sepClosureNormedField`, whose norm is the spectral
norm. That norm is nonarchimedean by `isNonarchimedean_spectralNorm`, so
$K$ is an ultrametric normed field. The Cauchy product estimate below needs
this.

## Subquotients

Let $\sigma$ be a representation of $T$ over $F$. The theorem
`Chevalley.hasAmbientSubquotients_of_isClosedSubgroup` applies because a
maximal torus is a closed subgroup. It gives a representation $\rho$ of
$G$, a representation $\tau$ of $T$, an injective intertwiner
$C:\tau\to\rho\circ i$ and a surjective intertwiner $D:\tau\to\sigma$, all
constant matrices over $F$. Over $K$ there are matrices $L$ and $R$ with
$LC=1$ and $DR=1$ (`exists_inverses`).

The remaining arguments in this section are pure matrix algebra. If
$CB=AC$ and $DB=ZD$, then for every $l$
$$
  Z^l = Z^l D R = D B^l R = D (LC) B^l R = (DL)\,A^l\,(CR),
$$
which is `subquotient_pow`. The compression $M\mapsto (DL)M(CR)$ is additive
and continuous. It therefore carries the exponential series
$\sum_l A^l/l!$ to $\sum_l Z^l/l!$ (`hasSum_subquotient`). Suppose also that
$CB'=A'C$ and $DB'=Z'D$. The cases $l=1$ and $l=0$ of the identity give
$Z'=(DL)A'(CR)$ and $(DL)(CR)=1$. Hence the compression carries the scaled
powers $(p^j)^{-1}(A'^{p^j}-1)$ to $(p^j)^{-1}(Z'^{p^j}-1)$, and their
limits correspond (`tendsto_subquotient`). The lemma `pair_subquotient`
combines the two statements: both limits in an exponential pair pass from
$(A,A')$ to $(Z,Z')$.

The intertwiners satisfy these relations for point matrices because they
intertwine the affine matrices over every algebra. They satisfy them for
tangent matrices by `intertwines_tangentMatrix`. That lemma evaluates the
intertwining relation at the dual-number point given by a kernel vector and
compares the $\varepsilon$-components. The kernel differential of
$\rho\circ i$ at $X$ equals that of $\rho$ at $di(X)$ by
`tangentMatrix_restrict`. Hence the hypothesis on $g$ gives the exponential
pair for every restricted representation $\rho\circ i$ at $(X,g)$.

## Weights over the separable closure

The base change $T_K$ is a split torus by `IsTorus.baseChange` and
`toriAreSplit_of_isSepClosed`. Let $\psi$ be a character of $T_K$ and let
$v$ lie in the $\psi$-weight space of $\sigma_K$.

- The kernel differential of $\sigma$ at $X$ sends $v$ to
  `diagramGeometricDifferential K T ψ X` $\cdot v$ (`differential_action`).
  This uses `tangentMatrix_mulVec_of_mem_characterSpace` and
  `tangentMatrix_baseChange`.
- For $s\in T_K(K)$, the matrix of the point
  `Lie.affineBaseChangeEquiv F K T K s` of $T$ sends $v$ to
  $\psi(s)\,v$ (`point_action`). This uses `characterSpace_affine` and
  `affineMatrix_baseChange`.

The weight spaces span by `iSup_characterSpace_eq_top_of_isSplitTorus`. So
two matrices that agree on every weight vector are equal
(`matrix_eq_of_weights`).

## The scalar exponentials and the torus point

Let $\chi$ be a character of $T_K$ and put $z_\chi=d\chi(X)$. By
`exists_weight_baseChange_of_characterSpan` there is a representation
$\sigma$ of $T$ in which $\chi$ has a nonzero weight vector $v$. The
exponential series of the kernel differential of $\sigma$ converges by the
subquotient transfer. Applying it to $v$ gives a convergent series
$\sum_l (z_\chi^l/l!)\,v$. A nonzero coordinate of $v$ then shows that the
scalar series $\sum_l z_\chi^l/l!$ is summable (`summable_of_mulVec`).

Let `sexp z` be the sum $\sum_l z^l/l!$; then `sexp 0 = 1`. If the series
converges at $a$ and at $b$, then `sexp (a + b) = sexp a * sexp b`
(`sexp_add`). The proof uses the nonarchimedean Cauchy product
`Summable.mul_of_nonarchimedean`, the binomial formula `Commute.add_pow'` and
`Nat.cast_add_choose`. The map $\chi\mapsto z_\chi$ is additive, being
`LocalExp.tangentValue`. So $\chi\mapsto$ `sexp` $z_\chi$ is a homomorphism
from the character lattice of $T_K$ to $K^\times$, whose inverse at $\chi$
is the value at $-\chi$. Since $T_K$ is split,
`EquivariantCharacterValueDescent.exists_characterValue_eq` gives
$s\in T_K(K)$ with
$$
  \chi(s)=\operatorname{sexp}(z_\chi)\qquad\text{for every }\chi .
$$
The point $t\in T(K)$ is `Lie.affineBaseChangeEquiv F K T K s`.

## Comparison with $g$

The group $G$ is smooth, so `exists_mono_matrixRepresentation` gives a
representation $\rho_0$ of $G$ whose morphism is a monomorphism. Its affine
matrices are then injective on points (`affineMatrix_injective`, from
`pointMatrix_injective`). Let $v$ be a $\psi$-weight vector of
$(\rho_0\circ i)_K$.

- The matrix $\rho_0(i(t))=(\rho_0\circ i)(t)$ sends $v$ to
  $\psi(s)\,v=\operatorname{sexp}(z_\psi)\,v$.
- The matrix $\rho_0(g)$ is the sum of the exponential series of the kernel
  differential of $\rho_0\circ i$ at $X$. This differential scales $v$ by
  $z_\psi$, so $\rho_0(g)$ sends $v$ to $\operatorname{sexp}(z_\psi)\,v$
  (`mulVec_of_series`).

By `matrix_eq_of_weights` the two matrices agree, and injectivity gives
$i(t)=g$.

## The exponential pair for the torus

Let $\sigma$ be a representation of $T$, with subquotient data
$\rho,\tau,C,D,L,R$ as above. Evaluate the intertwining relations at $t$
and use $\rho(i(t))=\rho(g)$. The pair for $\rho\circ i$ at $(X,g)$ then
passes by `pair_subquotient` to the pair for $\sigma$ at $(X,t)$, with $p$
the residue characteristic. This is `DiagramExpPair T.toGrp X t`.

## The function and the values

The function is $f=$ `sexp`. Then $f(0)=1$, and the summability above gives
`HasSum (fun m => z ^ m / m!) (f z)` at each $z=z_\chi$. The value
`diagramGeometricValue K T t χ` evaluates $\chi$ at the rational point
corresponding to $t$. By `affineBaseChangeEquiv_rationalCoeffEquiv` that
point is $s$. Its value is therefore $\chi(s)=f(z_\chi)$.

The ambient graph hypothesis supplies every convergence used. In
particular the proof imposes no inequality on the residue characteristic.

# Elliptic character comparison

`Langlands.Endoscopy.Transfer.Spherical.EllipticComparisonStatement` isolates the linear argument in Lemaire–Mœglin–Waldspurger, [*Le lemme fondamental pour l'endoscopie tordue*, §4.12, (5)–(11)](https://arxiv.org/abs/1506.03383). It gives a way to prove the [spherical spectral criterion](SpectralCriterion.md) on a span of elliptic distributions.

## The scalar on each line

An `EllipticFamily` uses a complex inner product space $V$ with a linear realization as distributions on the source orbital quotient. Write $L,R$ for the restrictions of the realized distributions to the left and right spherical tests. For each $i\in I$ there are two vectors $X_i$ (`triplet`) and $Y_i$ (`usual`). In §4.12 these represent, respectively, the character of the prescribed unramified elliptic triplet and the usual spectral transfer of the torus character. The indexing is by distinct weights, as after the identifications of characters and conjugacy classes in that argument.

Both vectors have character $\omega_i$ under an action of $\Gamma$. The characters are distinct, and the coordinate $v\mapsto\langle X_i,v\rangle$, linear in $v$, transforms by $\omega_i$. Both restrictions vanish on the joint kernel of these coordinates, and $L(X_i)(1)\ne0$. No finite dimension or completeness assumption is needed.

The statement asserts that there is a unique scalar $c$ such that $Y_i-cX_i$ is orthogonal to every $X_j$. It also asserts

$$
 Y_i=X_i\quad\Longleftrightarrow\quad
 L(Y_i)(1)=L(X_i)(1)\quad\text{and}\quad \|Y_i\|=\|X_i\|.
$$

The unit evaluation fixes the coefficient, and the norm checks for a remaining orthogonal component. In the application these equalities come from evaluating toral transfers on the units and comparing elliptic norms after averaging over the automorphism orbit. The abstract calculation takes the numerical equalities as inputs. It does not establish the unit fundamental lemma, the classification of the weights or the elliptic norm formula.

## Stable generators

Let $T$ be the map of orbital quotients under consideration. The stable generators $d_b$ pull back along $T$ to the realizations of $Y_{\iota(b)}$. Their auxiliary restrictions and both source restrictions of $X_{\iota(b)}$ are obtained from the respective Satake maps by a common linear functional $e_b$. The second kind of generator has zero auxiliary restriction and pulls back to the realization of a vector orthogonal to **all** $Y_i$.

Under the evaluation and norm equalities for every $i$, the statement concludes `Commutes` on the complex span of these two kinds of generators. In §4.12 the second kind accounts for the ramified part. The family of toral generators for the particular target may be empty. The comparison does not assert that these generators exhaust the stable spectrum or that they separate the stable quotient.

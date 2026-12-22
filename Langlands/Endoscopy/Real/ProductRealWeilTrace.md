# Recovering the two real Weil factors from the total character

`weilTrace` takes the matrix trace on all of the real Weil group. Two archimedean parameters of the same dimension have equal traces exactly when their general linear conjugacy classes agree (`weilTrace_iff`). The forward direction follows the character argument of `Endoscopy.CoTempered.StandardParameter.class_eq_of_character_eq`, using `commutingSemisimplicity.realWeil` for this group. The semisimplicity condition on each element of the complex subgroup suffices. `QuadraticFrobeniusPatching.equiv_of_character_eq` gives an intertwining equivalence, which in the given bases gives a single conjugating matrix. The reverse direction uses invariance of trace.

`sumWeilTrace` sums these characters with the Arthur dimensions as multiplicities. `Presents.sumWeilTrace_eq` computes it by tracing the standard block matrix. The result is $T=A+\xi B$, where $A$ is the trace on the symplectic factor, $B$ the trace on the orthogonal factor and $\xi$ the character in the embedding.

## Projection by the central involution

Put $a=-1$ in the complex subgroup. For a matrix involution $M$ with the trace of the identity, the idempotent $(1-M)/2$ has trace zero. Hence it vanishes by `LinearMap.IsIdempotentElem.trace_eq_zero_iff`. Applying this also to $-M$ shows that the two angular trace conditions at $1$ alone force the matrices at $a$ to be $-I$ and $I$, respectively. Consequently, for every real Weil element $w$, including those in the other component,

$$
  A(w)=\frac{T(w)-T(aw)}2,\qquad
  \xi(w) B(w)=\frac{T(w)+T(aw)}2.
$$

Here $\xi(a)=1$. In `AngularFactors` the character $\xi$ is trivial in even orthogonal dimension and is `realMark s.eta` in odd dimension. Its values are nonzero. `AngularFactors.unique_left` and `AngularFactors.unique` therefore recover each general linear class from the total formal sum for fixed shape and corresponding dimensions. This is a consequence of the presentation and parity hypotheses. It does not address conjugacy by a connected orthogonal group.

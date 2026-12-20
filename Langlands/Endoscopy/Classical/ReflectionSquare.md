# Symmetric and exterior squares in the reflection

For a nonarchimedean `LRep` $\phi$ of degree $k$, `squareL δ φ` acts on
matrices $Z$ satisfying $Z^t=\delta Z$. The basis `squareCoords` depends
only on $k$ and $\delta$. Under matrix coordinates on the tensor product,
transposition is the flip, so in characteristic zero the $+1$ and $-1$
spaces realize the symmetric and exterior squares. For the dual isometry
calculation of `ReflectionIsometry` take $\delta=-\epsilon$, giving $+1$
for odd special orthogonal and $-1$ for symplectic and even orthogonal,
including both discriminants. The construction makes sense for arbitrary
complex $\delta$ and uses no residual parameter.

`alternating_rank` gives $k(k-1)/2$. The strict upper triangle determines
an alternating matrix, and subtracting the transpose extends arbitrary
strict upper entries to such a matrix. `symmetric_rank` gives $k(k+1)/2$
by viewing symmetric entries as functions on unordered pairs with repetition.
The empty basis and the exterior square of a one-dimensional block therefore
cause no positive-rank assumption.

`squareL_act` identifies the action on the full source by
$Z\mapsto \phi(x)Z\phi(x)^t$. The map `squareInclusion` into the tensor
square intertwines it by `flatten_tensor`. Thus `isL_of_embedding` applies,
including for parameters with nontrivial Deligne factor. Differentiating
this intertwining relation on the Deligne root subgroup and using the
monodromy of `tensorL` proves `squareL_monodromy`. In matrix coordinates
the nilpotent operator is $Z\mapsto NZ+ZN^t$, where $N$ is the monodromy
of $\phi$. `squareL_twist` proves equality with the twist by $\chi^2$
when $\phi$ is twisted by any continuous Weil character $\chi$. This
uses the two scalar factors in the congruence action. It leaves monodromy
unchanged (`squareL_monodromy_twist`). In particular a norm twist of exponent
$s$ contributes exponent $2s$.

These constructions derive the pure parameter for the nonunitary cases of
Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§1.7 p. 25, §2.2 pp. 39–40 and Appendix A.5 pp. 147–148. The use of
invariant subspace coordinates and the differentiation are internal
verifications of the parameter and its associated monodromy.

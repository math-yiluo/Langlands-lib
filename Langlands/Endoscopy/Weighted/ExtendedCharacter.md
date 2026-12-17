# Extended characters in the absolute transfer factor

Mœglin–Waldspurger, *Stabilisation de la formule des traces tordue*, I.6.3,
p. 159, extends each of two unramified characters to a rational twisted
space, with value one on a prescribed hyperspecial coset. On p. 160 the
endoscopic extension enters the implicit factor inversely and the other
extension enters directly.

`ExtensionData` retains the group character $\chi$, a subgroup $K$ on
which it is trivial and a point $o$ of the twisted space. The construction
only needs the group and torsor laws. It applies when $Ko$ is the given
hyperspecial coset and triviality on $K$ has been established.

In the left chart at $o$, `value` sends $go$ to $\chi(g)$. The chart is
bijective, so this prescription gives a function on the whole space.
`value_of_mem` and `value_left` give normalization and equivariance.
`unique` uses the value at $o$ and equivariance to recover the function.
`rebase` permits any other origin of the same coset.

Writing $x=ay$ and commuting the two torsor actions shows that the ratio
of the values at $g^{-1}xg$ and $x$ is
$\chi(g)^{-1}\chi(\operatorname{Ad}(y)g)$. Taking $x=y$ first makes the
ratio one for $g$ in the centralizer of $y$. Thus `value_conj_of_mem`
gives invariance on the whole twisted space. In left coordinates
`value_conj_left` uses ordinary conjugacy invariance of the character.

`mwAbsoluteAt` evaluates both extensions in the
[absolute product](AbsoluteTorusFactor.md). The rational arguments are
separate from the geometric adjoint torus data. `mwAbsoluteAt_cosets`
reduces the product on the two prescribed cosets to the expression in
[the integral calculation](UnramifiedPairing.md). For supplied transport
of the pinned torus and a rational conjugating element centralizing a
base point, `mwAbsoluteAt_transport` shows that only the restricted
pairing character remains in the change of the product.

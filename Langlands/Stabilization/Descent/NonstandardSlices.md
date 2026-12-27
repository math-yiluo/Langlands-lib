# Local slices of the descended coefficient

The theorem in Mœglin–Waldspurger, *Stabilisation de la formule des
traces tordue*, vol. 2, VI.5.6, p. 699, compares tensors of local
stable distributions supported on the nilpotent cones. For the
exponential descent of the coefficient at the identity,
`NonstandardSlicesStatement` characterizes the existence of such
a tensor by a local condition on the slices of the descended form.

`Rows` specifies the orbital forms defining a local quotient $Q_v$
with projection $q_v$. In the intended application these are the
stable orbital integrals of the corresponding side of VI.5.6 (4)
in the chosen Haar coordinates. The criterion works for any such
family of linear forms. `nilSpaces` uses `Local.nilDual` on each
quotient, and `NilTensor` is their algebraic tensor product.

Assume the extension and support conditions `Chart.GermConditions`
and let $H$ be the multilinear functional obtained by descent.
`FiniteSlices` means that for every place $v$ there is a single
finite-dimensional subspace $W_v\subseteq Q_v^*$ such that, for
every choice of tests at the other places, the functional
\[
 t\longmapsto H(f_1,\ldots,t,\ldots)
\]
is $d\circ q_v$ for some $d\in W_v$. The subspace may depend on
the place and the global distribution. It need not consist of
nilpotently supported functionals.

This condition is equivalent to the existence of a unique element
of `NilTensor` whose values on product tests are the coefficient
evaluations on all group test extensions (`Chart.Realizes`). The
germ condition supplies the nilpotent support of the slices. The
criterion leaves their finite-dimensionality and factorization
through the stable quotients to be established geometrically.

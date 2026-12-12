# Toric specialization of the absolute inertia augmentation

Let $V$ be the ring of integers of a nonarchimedean local field $K$. Fix a
separable closure $\Omega$ which is algebraically closed. Write $W$ for the
integers of the fixed field of absolute inertia. Take a Néron model $N$ of an
abelian variety over $K$ and a prime $\ell$ invertible in $W$.

`inertiaFixedFieldSpecialTateEquiv` reads the rational Tate module of the
geometric special fibre of the strict model over $W$ at the geometric special
point of $N$. It is induced by `inertiaFixedFieldSpecialPointsEquiv`.
`inertiaFixedFieldComponentTateEquiv` first maps from the identity component
by the equivalence induced by inclusion.

The comparison `inertiaFixedFieldSpecializationEquiv_symm_compare` identifies
two lifts of a special Tate vector to the geometric generic fibre. Write the
vector as the specialization of a vector on the strict integral points.
The formula `inertiaFixedFieldSpecializationEquiv_on_restriction` identifies
its inverse image in the absolute inertia invariants. The underlying generic
vector agrees with the one from the strict model by compatibility of
restriction with Tate base change.

Given a split semiabelian presentation of the strict geometric special
identity component, `inertiaFixedFieldSpecializationEquiv_mem_toric` proves
that an inertia invariant belongs to the augmentation subspace exactly when
its specialization in the identity component comes from the split torus.
Indeed, `map_range_toricTateInclusion_inertiaFixedField` identifies the
augmentation with the transported range of the toric inclusion. Applying the
comparison to the image of each torus vector identifies the witnesses for
membership on the two sides.

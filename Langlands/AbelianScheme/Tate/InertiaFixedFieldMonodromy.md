# Tate monodromy over the fixed field of local inertia

Let \(K\) be a nonarchimedean local field, \(\Omega\) an algebraically closed
separable closure, and \(E=\Omega^I\) the fixed field of local inertia.
`inertiaGenericPointAction` acts on the finite étale fibres of \(K\) at
\(\operatorname{Spec}\Omega\to\operatorname{Spec}E\to\operatorname{Spec}K\).
Its image equals that of the finite étale fundamental group of \(E\).

For an abelian variety over \(K\), rational Tate base change intertwines
the monodromy over \(E\) with the action of its image over \(K\). The proof
of `map_inertiaFixedFieldAugmentation` applies this comparison to each image
of \(g-1\) and takes the sum of those images. Each action supplies all group
elements needed for the sum by the equality of images.

Suppose the base changed abelian variety has semiabelian reduction over
the strict trait of \(E\), with \(\ell\) invertible in its valuation ring.
`hasSquareZeroMonodromy_of_inertiaFixedField` transfers the square-zero
identity from `strictHenselianSemiabelianEchelonTwo` to local inertia.
`map_range_toricTateInclusion_inertiaFixedField` identifies the subspace
spanned by the inertia differences with the toric rational Tate subspace,
using the strict-trait specialization and Tate base change.

When \(\ell\) is coprime to the residue characteristic,
`exists_inertia_range_eq_toricTate` finds a single inertia element whose
operator minus the identity has this image. The square-zero identity gives
an element detecting the common fixed space via finite torsion. The
invariant nondegenerate form on the strict-trait Tate module transports to
the original module and converts the equality of fixed spaces to equality
of images.

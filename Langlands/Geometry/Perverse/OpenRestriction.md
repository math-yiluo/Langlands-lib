# Open restriction and extension by zero

Let $j:U\hookrightarrow X$ be an open immersion into a scheme of finite
type over a field. Use the condensed $\overline{\mathbf Q}_\ell$ model
of `Basic`. `OpenExtensionStable` asks that levelwise extension by zero
preserve bounded constructibility. Given this property, `extendByZero`
is the restricted functor and `extendPull` is its adjunction with `pull`,
obtained from the derived open immersion adjunction.

`OpenRestrictionStatement` asserts stability, invertibility of the unit
$1\to j^*j_!$, preservation of the middle upper bound by $j_!$, and
preservation of both middle bounds by $j^*$. There is no separatedness
assumption on $X$. This statement concerns the support and orthogonality
conditions in `Basic` and does not assume existence of truncations.

The construction adapts the restriction of extension by zero in
`WeilConjectures.SixFunctors.ProEtale.ModuleObject.Derived.BoundedConstructible`.
The middle bound assertions come from testing support on the open and
its complement, then applying the defining orthogonality by adjunction.
They give the restriction needed for intermediate extension on the heart.

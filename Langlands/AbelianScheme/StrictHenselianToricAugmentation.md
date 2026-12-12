# The toric Tate module as the monodromy augmentation

Let \(W\) be a strictly Henselian discrete valuation ring with fraction field \(L\),
and let \(\ell\) be invertible in \(W\). Suppose the geometric special identity
component \(J\) of the Néron model of an abelian variety over \(L\) is an extension
of an abelian variety by a split torus \(T\). The map `NeronModel.toricTateInclusion`
embeds \(V_\ell(T)\) into the geometric generic Tate module through \(V_\ell(J)\)
and the inverse of `NeronModel.inertiaInvariantTateEquiv`.
The theorem `strictHenselianToricAugmentation` identifies the range of this map
with the sum of the images of \(g-1\) for generic monodromy operators \(g\).

The inclusion of the range in the augmentation is the identity-component form of
`strictHenselianToricKernelAugmentation`, the toric inclusion from SGA 7 I,
Exposé IX, Théorème 2.4. The invariant nondegenerate pairing gives
\(\dim I + \dim V^{\pi_1} = \dim V\), where \(I\) is the augmentation and \(V\)
is the geometric generic Tate module. Specialization identifies \(V^{\pi_1}\)
with \(V_\ell(J)\), whose dimension is \(2\dim J-\dim T\) by the split semiabelian
rank formula. Since \(\dim J\) is the dimension of the generic abelian variety,
the augmentation has dimension \(\dim T\). The toric map is injective and its
source has a linearly independent family indexed by the split torus factors,
so its range already has dimension at least \(\dim T\).

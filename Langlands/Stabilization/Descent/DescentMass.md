# The Tamagawa factor at a rational lift

`DescentMassStatement` specializes the calculation of Mœglin–Waldspurger,
*Stabilisation de la formule des traces tordue*, vol. 2, VII.7.10–16,
pp. 900–916, to `DescentUniform.Row`. It takes the three maps of the
obstruction calculation, the finite index of their joint image and
the identification of that index with the order of the row's parameter
group. The number field and the places \(V\), including the infinite
places, are fixed.

For a lift \(d\), let \(m\) be its `Volume`, \(i_F\) and \(i_V\) the
indices of `m.G` and `m.GV`, and \(v\) the covolume of `m.lattice` for
`m.μ`. For the finite lift set \(D\) and homogeneous parameter group
\(P_0\) the conclusion at this lift is

\[
 \frac{|P_0|}{|D|} = C^{-1}\tau(m)i_F^{-1}i_V v^{-1},
 \qquad a=i_V^{-1}.
\]

The inverse on \(C\) follows the proposition on p. 900 and the
corollary on p. 916, with \(C\) as on p. 830. The local scalar \(a\)
is the factor of VII.5.9, p. 831. The statement also gives a finite
local index and nonzero \(\tau(m)\) and \(C\) at every lift. It imposes
no nonemptiness condition on \(D\). All conclusions are pointwise in
the lift, hence vacuous when \(D\) is empty.

The result is conditional on the named measure and index results and
`DescentMass.Inputs` at each lift. These data express the identifications
of VII.7.15 by using the groups and measured lattice at the lift itself.

* `DescentMeasure.Realization` is used on \(D\) with the cokernel order of
  a torus resolution, as in VII.7.11–12.
* `Comparison` gives the fundamental domain and the finite component
  fibres in VII.7.13. The local map into the product of component groups
  has kernel `m.GV` and can have proper image.
* `Lattices` specifies the duality, logarithm, exponential and lattice
  identifications of VII.7.14. The component order in `descentConstant`
  from the intersection of dual tori is taken on the actual subgroup
  in the exponential presentation. The character restriction used for
  the two Tamagawa measures also enters the lattice comparison.
* A local group isomorphism transports the subgroup defining \(a\) to
  `m.GV`, as used in VII.8.1, p. 916.

Construction of the arithmetic data from a twisted group remains a
separate requirement.

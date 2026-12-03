# Second countability for covers with an open local splitting

`LocalSplitData.secondCountableTopology` proves second countability for the topology from
a local splitting when the projection is surjective, the base group is second countable,
and the kernel is countable. A countable dense subset of the base
meets every coset of the open subgroup that is split. Chosen lifts of this dense set, multiplied
by elements of the kernel, give a countable collection of translates of the lifted subgroup
covering the total group. Every translate is open and homeomorphic to the split subgroup.

`generalLinearGroup_secondCountableTopology` uses the topology on units induced by the
embedding into the product of the matrix ring and its opposite ring by the unit and its inverse.
For a nonarchimedean local field, `localSplit_secondCountableTopology` combines the matrix
case with the Library's second countability of the field and the identification of the
cocycle extension's kernel with the image of its coefficients.

`localSplit_rank_le_aleph0` applies `Whittaker.MirabolicRigidity.rank_le_aleph0` to a
smooth irreducible complex representation of this cover. The rank bound makes
`countableDimensionalSchur` applicable to the block actions.

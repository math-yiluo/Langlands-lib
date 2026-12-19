# Integral normalizations of Haar measures on a unipotent radical and its Lie algebra: proof

`Langlands.Endoscopy.Weighted.unipotentHaar` proves
[`UnipotentHaarStatement`](UnipotentHaar.md): for a connected reductive
\(G\) over a nonarchimedean local field \(F\), an integral model \(M\) with
connected reductive special fibre and a cocharacter \(\chi\) of the model with
generic cocharacter \(\lambda\), the integral Lie lattice
\(\mathfrak k\) is compact and open in \(\mathfrak g\), there is a Haar
measure on \(U(F)\), \(U = U_G(\lambda)\), giving \(U(F) \cap K\) mass one,
and there is an additive Haar measure on
\(\mathfrak u = d\iota(\operatorname{Lie} U)\) giving
\(\mathfrak u \cap \mathfrak k\) mass one. These are the normalizations of
\(du\) and \(dN\) in J.-L. Waldspurger, *À propos du lemme fondamental pondéré
tordu*, Math. Ann. 343 (2009), §4.4, p. 146. The proof uses only the axioms
`propext`, `Classical.choice` and `Quot.sound`.

The topologies and \(\sigma\)-algebras are those of the statement: the module
topology `moduleTopology F` on \(\mathfrak g\) = `RationalLie.Space G` with its
Borel \(\sigma\)-algebra, `rationalPointTopology F` on \(G(F)\) with its Borel
\(\sigma\)-algebra, and the subspace topologies and induced
\(\sigma\)-algebras on \(\mathfrak u\) and \(U(F)\). The induced
\(\sigma\)-algebras are the Borel \(\sigma\)-algebras of the subspace
topologies (`Subtype.borelSpace`).

## Smoothness of the model

`IntegralModel.isSmooth_of_reductive_localField` turns the two reductivity
hypotheses (generic and special fibre) into `M.IsSmooth`. The generic group
\(G\) is smooth (`IsConnectedReductive.smooth`), hence locally of finite type,
so \(G(F)\) is a topological group (`rationalPoint_isTopologicalGroup`).

## The lattice is compact and open

`UnipotentHaar.exists_basis_lattice`. Since the model is smooth,
`IntegralModel.lieLattice_isLattice` says that the Lie lattice
`M.lieLattice` is an \(\mathcal O_F\)-lattice in the Lie algebra: it is
finitely generated and spans it over \(F\). The ring \(\mathcal O_F\) is a
discrete valuation ring, hence a principal ideal domain, and \(F\) is
torsion-free over it, so the lattice is a free \(\mathcal O_F\)-module
(`Submodule.IsLattice.free`); choose a basis \(b_1,\dots,b_d\)
(`Module.finBasis`). By `Module.Basis.extendOfIsLattice` the same vectors form
an \(F\)-basis \(B\) of \(\mathfrak g\) (transported along the identity
`GenericLie.equiv`). A vector \(x\) lies in \(\mathfrak k\) if and only if all
its \(B\)-coordinates lie in \(\mathcal O_F\): if \(x = \sum_j c_j b_j\) with
\(c_j \in \mathcal O_F\) then \(x\) lies in the lattice because the lattice is an
\(\mathcal O_F\)-submodule; conversely, for \(x\) in the lattice the
\(\mathcal O_F\)-coordinates of \(x\) in \(b\) are also its \(F\)-coordinates in
\(B\) (`Module.Basis.sum_repr`). The same argument appears for the hyperspecial
lattice in the module `Langlands.Endoscopy.Weighted.HyperspecialExponential.Coordinates`.

`UnipotentHaar.isCompact_isOpen_lattice`. For the module topology every
\(F\)-linear map out of \(\mathfrak g\), and every \(F\)-linear map out of
\(F^d\) with its product topology (which is the module topology,
`IsModuleTopology.instPi`), into a topological \(F\)-module is continuous
(`IsModuleTopology.continuous_of_linearMap`). Hence the coordinate isomorphism
`B.equivFun` \(: \mathfrak g \to F^d\) is a homeomorphism, and \(\mathfrak k\) is
the preimage of \(\mathcal O_F^d = \prod_j \mathcal O_F\). The ring
\(\mathcal O_F\) is compact (`IsNonarchimedeanLocalField.isCompact_closedBall`)
and open (`Valuation.isOpen_integer`) in \(F\), so \(\mathcal O_F^d\) is compact
(`isCompact_univ_pi`) and open (`isOpen_set_pi`, finitely many factors), and so
is \(\mathfrak k\).

## The Haar measure on \(U(F)\)

The dynamic subgroup functor \(U_G(\lambda)\) is represented by the closed
immersion `Dynamic.Affine.unipotentHom λ`
(`Dynamic.Affine.isRepresentedBy_unipotentHom`,
`Dynamic.Affine.isClosedSubgroup_unipotentHom`). Since \(F\) is Hausdorff
(`BruhatTits.localField_t2Space`), `PointTopology.isClosed_rationalPoint_subgroup`
shows that \(U(F)\) is closed in \(G(F)\). The group \(K = M(\mathcal O_F)\) is
compact (`IntegralModel.isCompact_integralPoints_localField`) and open
(`IntegralModel.isOpen_integralPoints_localField`) in \(G(F)\). The inclusion
of the closed subgroup \(U(F)\) is a closed embedding, so
\(U(F) \cap K\), the preimage of \(K\), is compact in \(U(F)\); it is open as
the preimage of an open set, and it contains \(1\). It is therefore a compact
set with nonempty interior, and `Measure.haarMeasure` normalized by it is a
Haar measure on the topological group \(U(F)\) with
\(du(U(F) \cap K) = 1\) (`Measure.haarMeasure_self`).

## The Haar measure on \(\mathfrak u\)

`UnipotentHaar.isClosed_submodule`. Every \(F\)-subspace \(W\) of an
\(F\)-vector space \(V\) with the module topology is closed: \(W\) is the set of
vectors on which every linear form vanishing on \(W\) vanishes
(`Subspace.dualAnnihilator_dualCoannihilator_eq`), each linear form
\(V \to F\) is continuous for the module topology and \(F\) is Hausdorff, so
\(W\) is an intersection of closed sets.

Apply this to \(\mathfrak u\), the range of the differential
`Lie.targetMapLinear (Dynamic.Affine.unipotentHom λ) F`. The inclusion
\(\mathfrak u \to \mathfrak g\) is a closed embedding, so
\(\mathfrak u \cap \mathfrak k\) is compact in \(\mathfrak u\); it is open and
contains \(0\). The space \(\mathfrak g\) is a topological additive group for
the module topology (`IsModuleTopology.isTopologicalAddGroup`), hence so is
\(\mathfrak u\), and `Measure.addHaarMeasure` normalized by
\(\mathfrak u \cap \mathfrak k\) is an additive Haar measure on \(\mathfrak u\)
with \(dN(\mathfrak u \cap \mathfrak k) = 1\) (`Measure.addHaarMeasure_self`).

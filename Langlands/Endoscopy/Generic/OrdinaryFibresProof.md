# Counting rational orbits by pinned tangent coordinates

`ordinaryFibres` proves `OrdinaryFibresStatement`. Each image fibre has a
finite rational transversal, even if it meets several stable classes. The
root hypothesis `C.CarriesRoots` enters only when assembling `OrdinaryFinite`.

## Bounding the possible coordinates

First consider the pinned tangent vectors chosen for a family of rational
Lie elements in one geometric orbit. For a nonempty
family, fix one member. A conjugator to that member, composed with the two
conjugators giving the pinned presentations, conjugates the corresponding
toral vectors over the algebraic closure. Transfer this equality to the
base changed group. `conj_coord` shows that their character coordinates
differ by a Weyl element. The Weyl group is finite and the coordinates
determine the tangent vector on a split torus, so only finitely many
vectors occur. The empty family gives an empty range.

## Passing between the two sides

Choose a diagram at each point of a fibre. By `ordinaryClasses` the two
toral vectors in an admissible identification are related by the
differential of an isomorphism inducing the specified cocharacter map.
These isomorphisms coincide because cocharacters detect morphisms from a
split torus. Applying the inverse differential shows that the two vectors
on one side agree exactly when their partners on the other side agree.

For fixed \(y\), the \(H\)-coordinates thus have finite range. Equal
coordinates give equal \(S\)-coordinates and hence conjugate intermediate
points. The inner comparison in `ordinaryClasses` gives stable conjugacy
of the images in \(G\). For fixed \(x\) the same comparison first gives
stable conjugacy of the intermediate points. Now the \(S\)-coordinates
have finite range and equality implies stable conjugacy on \(H\).

The lemmas `OrdinaryFibres.forward` and `OrdinaryFibres.reverse` carry
out these arguments for arbitrary subsets of the diagram fibres, with
fields in any common universe. `ordinaryFibres` applies them to the image
fibres using the existence clause of `OrdinaryGeometry`.

## Choosing representatives inside the given set

The charts in the diagrams certify regularity in both fibres. For each
coordinate value, choose a member of its fibre and use `stableReps` for
its stable class. The rational orbits meeting the original set lie in a
finite union of the resulting finite sets of orbits. Choose a point of
the original set in each orbit met and enumerate these orbits by `Fin n`.
This yields representatives in the fibre itself, without any assumption
that the chosen subset is closed under rational conjugacy. Finally
`ordinaryRegular` adds the stable class clauses under root compatibility.

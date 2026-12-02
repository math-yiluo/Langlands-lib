# Scalar extension of the Rosati-symmetric cotangent quotient

For a commutative `K`-algebra `L` and indexed operators `ρ` on `V`, `baseChangeAction ρ L` extends each operator to `L ⊗[K] V`. The same involution indexes the extended operators. `cotangentBaseChangeEquiv` identifies the scalar extension of the original quotient with the symmetric quotient on the extended action.

The tensor base-change isomorphism sends the extended symmetric and balancing generators to generators on the extended module. For the reverse inclusion, bilinearity reduces both arguments to pure tensors. In the case of two pure tensors with coefficients `c` and `e`, each relation is the image of the corresponding relation over `K` multiplied by `c * e`. Commutativity of that coefficient product handles the interchange in the symmetry relation. The equality of the relation submodules gives the quotient isomorphism. For extension of fields, `finrank_cotangent_baseChange` then uses invariance of vector-space dimension under scalar extension.

This is the scalar extension step in Lan’s computation of the dimension of the symmetric quotient over a splitting field. The statement here extends the linear operators indexed by the original action. If one also extends the acting algebra, the balance identity for linear combinations of those extended operators follows from bilinearity.

Source: K.-W. Lan, *Arithmetic compactifications of PEL-type Shimura varieties*, Harvard PhD thesis, 2008 edition revised 14 March 2021, proof of Corollary 2.2.4.12, printed p. 160 (PDF p. 188). Literature ID `lan-2008-pel-thesis-revision-2021`, SHA-256 `a7a454f5d0735f4bf11f00a8afc14c361c5fc2cefd691d7466f7620ab4c3a079`.

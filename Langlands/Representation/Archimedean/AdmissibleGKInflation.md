# Finite-dimensional intertwiners and inflation of admissible representations

The definition of `IsAdmissibleGKModule` tests continuous finite matrix
representations. `finiteDimensional_intertwiningMap_of_isAdmissible`
uses the matrices in a basis of a finite-dimensional representation to
give the same finiteness for its intertwiner space.

For a topological quotient homomorphism `φ : G → H` and an admissible
representation `ρ` of `H`, consider the intertwiners from a given finite
continuous `G`-representation `η` into `ρ ∘ φ`. Their common kernel is
`intertwinerKernel η (ρ.comp φ)`. It is `G`-invariant. On the quotient by
that subspace, the kernel of `φ` acts trivially, since it acts trivially
after each intertwiner. Thus the quotient descends to an `H`-representation,
with continuous coefficients by the quotient topology. Each of the given
intertwiners descends to an intertwiner from this finite-dimensional
representation into `ρ`, so the original intertwiner space is
finite-dimensional. This construction follows directly from the
finite-multiplicity definition of admissibility and the quotient group
universal property.

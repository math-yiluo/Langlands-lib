# Isometric period frames from geometric cyclicity

`CrystalPeriod.liftPeriodIsometry` produces equivariant isometric coordinates on the descended dual, identifying the reference lattice of a hyperspecial level with the lattice spanned by the descended dual basis.

The input includes a Witt basis satisfying the period equation, the fixed field and integral intersection properties for its coefficient field, integral pullbacks for the order, a cyclic vector for their reduced transposes over a field algebraic over the prime field, and the rank equality with the regular representation. It also requires a descended form normalized by a Witt unit. Its defining operator must be surjective, alternating under evaluation, compatible with the involution and self-dual on the integral dual.

The proof uses `periodGenerator` to lift the reduced generator. The descended basis computes the dimension and proves that the lattice spans. The fixed dual spans after extension of scalars, so surjectivity makes the descended form perfect. Alternation descends by evaluation and `fixedLattice_selfDual` transfers integral self-duality. These are precisely the inputs used by `periodIsometryOfGenerator` to correct the frame while preserving the lattice.

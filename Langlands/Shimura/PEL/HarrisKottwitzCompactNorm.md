# Norm correction over a compact local base

For $s,d$ in a commutative ring, `normApprox s d I` consists of the pairs satisfying $s(x^2+xy+dy^2)=1$ modulo $I$. If $s$ and $4d-1$ are units and the quotient is finite, `quadraticNorm_finite` gives such a pair in the quotient. Any lifts lie in `normApprox`.

`quadraticNorm_compact` uses the nested intersection theorem on the compact space of pairs. For a descending sequence of closed finite-index ideals with zero intersection, the approximation sets are closed and nonempty. Every pair in their intersection is an exact solution.

`quadraticNorm_finiteAlgebra` applies this argument to a commutative algebra finite as a module over a compact Hausdorff Noetherian local ring $B$. In the module topology the algebra is a compact topological ring. The extended powers of the maximal ideal have finite index by `Submodule.finite_quotient_smul`. Their preimages under a finite free presentation are compact submodules of a Hausdorff space, so the quotient topology makes the extended ideals closed. Krull's intersection theorem for finite modules gives separation. This supplies the integral norm calculation for a commutative algebra of lattice operators over the $p$-adic integers.

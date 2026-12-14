# The diagonal subgroup of Hermitian triples

`frameExtension` inserts each component of a rational triple into $R\otimes_{\mathbb Q} B$ by $x\mapsto 1\otimes x$. The diagonal map `frameDiagonal` uses this construction for $R=\mathbb R$ and $R=\mathbb A_{\mathbb Q,f}$. It is injective by the real component. `frameLattice` is its range, identified by `frameLatticeEquiv` with $B^3$. For finite-dimensional $B$ this gives countability. These are algebraic assertions about the subgroup.

The formulas of `HermitianTracePhase` commute with this extension. Indeed the involution acts on the second tensor factor and extension respects multiplication and addition. Applying `regularTrace_one_tmul` gives `frameTracePolar_extension` and `frameTraceValue_extension`.

Right multiplication by a rational unit commutes with the extension in each component. The simultaneous additive automorphism `adelicFrameRight` thus permutes the diagonal subgroup, with permutation given by transporting the rational right action along `frameLatticeEquiv`. This is the lattice condition for a change of frequency in the quadratic Fourier identity.

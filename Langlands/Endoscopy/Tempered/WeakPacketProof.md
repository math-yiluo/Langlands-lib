# Matching components and realizing a character with one member at each place

`WeakGlobalization.weakPacket` proves [WeakPacketStatement](WeakPacket.md).
The argument works on the determinant subspace `Signs.raw` throughout.
In particular it never quotients this subspace by a sign outside it.

1. `Signs.identifies` compares the kernels of the two presentation maps.
   Both are the scalar multiples of `z` that belong to `raw`. The two
   quotient isomorphisms therefore identify the component groups and
   send each determinant vector to the same vector on the other side.
   Surjectivity of the first projection gives uniqueness.
2. Suppose the restriction of a projected vector $x$ vanishes at every
   base place. At a singleton row with $z_i=0$ the local scalar equation
   gives $x_i=0$. This also holds on inactive coordinates by definition.
   If $z_i=z_j=1$, two singleton rows at the same place give $x_i=x_j$.
   A single row $\{i,j\}$ also suffices, since $x_i+x_j=c(1+1)=0$.
   Hence $x$ is scalar on the support of $z$ and zero elsewhere, including
   the case of empty support. `Repetition.joint_kernel` uses the global
   center relation to conclude that the component is trivial.
3. `Repetition.evaluate` maps a component to the evaluations of all
   packet labels at the base places. Local separation and the kernel
   calculation prove injectivity. Dualizing, `coefficients` extends any
   prescribed linear form on the global components to the coordinate
   space. Expanding in coordinate vectors gives a sum of pulled-back
   labels with coefficients in $\mathbf F_2$.
4. `Repetition.covers` uses `copy` to allocate one distinct place to
   each coordinate. A coefficient of one calls for a member with the
   same pulled-back label there. A coefficient of zero calls for a
   trivial pullback, as does every unallocated place. Reindexing the sum
   along this injection proves the required equality.

For the Levi use the residual presentation, and for the full unitary
parameter use the ambient presentation. These applications retain all
presentation and repetition hypotheses of the statement. In particular
the proof constructs neither the simple globalizations realizing the
prescribed rows nor the local real packet correspondence.

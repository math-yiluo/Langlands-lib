# Proof of the signed trace identities

`signedTrace` proves `SignedTraceStatement`. Write $J$ for the signed
antidiagonal matrix. The identities $J^tJ=JJ^t=1$ give preservation of the
unit and reversal of products for $S(X)=J\sigma(X)^tJ^t$. The entries of
$J$ are fixed by $\sigma$, and $J^2$ is scalar. Expanding $S(S(X))$ and
commuting this scalar through $X$ gives involutivity. Transposing the
formula verifies commutation with transpose, and applying it on units
gives the relation to the twist by the definition of `glTwist`.

Cyclic permutation cancels $J^tJ$ inside the matrix trace. Transposing
leaves trace unchanged and the field trace is invariant under $\sigma$.
Consequently $S$ preserves the composite trace. Product reversal and
cyclicity imply that $S$ preserves the pairing $B$. On opposite
eigenspaces this gives $2B(X,Y)=0$, hence orthogonality. Cyclicity also
gives symmetry and, after expanding both brackets, the commutator identity.

For right nondegeneracy, test a matrix $Y$ in the right radical against
matrices with just one entry $a$ at $(j,i)$. The result is
$\operatorname{Tr}_{E/F}(aY_{ij})=0$ for all $a$. The separable trace
pairing is nondegenerate by `traceForm_nondegenerate`, so each entry of
$Y$ is zero. Symmetry supplies left nondegeneracy.

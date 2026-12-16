# The punctured frame determines the rank

`Langlands.GroupScheme.Loop.latticeFrame` proves `LatticeFrameStatement`.
For a lattice $L$ over $A$, `Lattice.isBaseChange` proves that the inclusion
of $L$ into $A((t))^r$ exhibits extension of scalars from $A[[t]]$ to
$A((t))$. It checks the module localization property at the powers of $t$.
These powers act invertibly on the target, every column can be multiplied
into $L$ by a power using `Lattice.exists_pow_smul_mem`, and the inclusion
is injective. The induced tensor equivalence takes $1\otimes x$ to $x$.

The rank function on the spectrum of $A[[t]]$ is locally constant because
$L$ is finite projective, hence finitely presented and flat. On pulling it
back along the spectrum map from $A((t))$, the base change above gives the
rank of a product of $r$ copies of $A((t))$. At each prime this rank is $r$.
The spectrum map has dense image since the coefficient inclusion of power
series into Laurent series is injective. Continuous functions to the natural
numbers which agree on this image agree everywhere. The argument also works
for the zero ring, since a prime of the Laurent series ring is only used
inside the pointwise calculation on its spectrum.

# Blocks in the similitude Iwahori

The inverse adjoint on a fixed coefficient factor is the antidiagonal twist.
It preserves a block on reversal-stable coordinates and agrees there with the
antidiagonal twist in the smaller rank. This gives `fixedBlockEmbedding`,
extending the two-coordinate embedding to any reversal-stable block.

The Iwahori conditions on a twist-fixed element supported in one factor orbit
can be checked in one factor. For a paired orbit, integrality passes to the
inverse adjoint. The strict lower bounds pass first to the inverse by
triangularity modulo the maximal ideal, then to the conjugate factor by the
entry formula for the twist. A block embedding on increasing coordinates
preserves strict lower bounds.
# Block embeddings for local Iwahori calculations

`IwahoriBlockEmbedding` records a block homomorphism, its component at the
chosen index, the identity components off its orbit, and its compatibility
with the unitary involution. Integral blocks with strict lower entries lift
to the Iwahori subgroup. Agreement at the chosen index determines agreement
on the orbit by the unitary equation.

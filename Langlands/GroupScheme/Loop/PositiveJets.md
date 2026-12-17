# Finite jets of a smooth affine group on the disc

Let $G$ be a smooth affine group over $R=K[[t]]$. The group `Jets.group n G`
is the Weil restriction from $B_n=R/(t^n)$ to $K$ of the base change of
$G$ to $B_n$. The finite free algebra calculation in `DiscTensor` allows
the affine Weil restriction theorems to apply. The group is smooth and
affine, and it is commutative if $G$ is.

`Jets.points` identifies its points over any commutative $K$-algebra $A$
with $G(B_n\otimes_K A)$ by combining the Weil restriction and base change
point equivalences. Their naturality gives both compatibility with
coefficient maps and compatibility with a homomorphism of models.
Applying the truncation map of `DiscTensor` to a positive loop therefore
gives a natural projection `Jets.projection` compatible with these
homomorphisms.

For $n>0$ the projection is surjective on every test algebra. Indeed,
$A[[t]]$ is complete for the kernel $(t^n)$ of the surjective truncation
map, so the affine smooth lifting theorem applies. Finally, if a loop has
trivial projection, applying the tensor description of the truncated disc
in the other direction gives triviality in $G(A[[t]]/(t^n))$. This makes
the projection usable with congruence bounds for a change of model.

# The diagonal summand of a regular virtual reference

Write $M=K[\gamma]$ for the subfield generated in the division algebra $A$.
On the given abelian variety up to isogeny, $M$ acts through both the reference
map $\rho$ and restriction of the PEL action. These actions commute and agree
on $K$. Their joint ring map `VirtualReference.doubleAction` on
$M\otimes_K M$ sends the separable diagonal projector to `diagonalEnd`.
This rational endomorphism is idempotent and commutes with $\rho(M)$, hence
with the virtual Frobenius, which is the image of the specified generator.

For any ring representation on a module, `diagonalEnd_fixed_iff` identifies
the fixed vectors as those on which the two actions agree. In a frame over a
commutative rational algebra $H$ identifying the two actions with right and
left multiplication, these are exactly the vectors from $H\otimes_{\mathbf Q} M$
when $\gamma$ is regular (`diagonalEnd_frame`). Indeed, agreement implies
commutation with the generator. The centralizer of the generator is $M$ by
regularity and its formation commutes with extension of scalars. Conversely
all elements from this commutative algebra commute with every element of $M$.
This is a derived construction for comparing the realizations of one summand.

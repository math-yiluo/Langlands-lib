# Extending a frame of the diagonal summand

Let $I$ split the diagonal idempotent on a virtual reference, and let
$M=K[\gamma]$ for the regular rational similitude. A `DiagonalWeilFrame`
consists of an equivariant away Tate frame of $I$, an adelic coordinate
on the Tate twist, and a rational linear functional $g$ on $M$. The frame
identifies the away Tate module of $I$ with a single copy of the extended
field algebra. For the inclusion of $I$ followed by the left action of
$a$, the reference Weil pairing evaluated on the images of $1,x$ must
have coordinate $g(x)$.

`extend_diagonal` extends any such equivariant frame to the whole
bimodule. The reference already supplies a bimodule frame, and its
restriction to $I$ is another equivariant frame. Their transition commutes
with multiplication by the field and is adelic linear. Tensor induction
shows that it is multiplication by the image of one, which is a unit by
surjectivity. Right multiplication by the same unit inside the ambient
algebra changes the original frame without disturbing either action.

Assume the Hodge functional $x\mapsto H(a,ax)$ is nonzero and the away
adele ring is nontrivial. `DiagonalWeilFrame.exists_rationalAwayFrame`
uses the extended frame to exhibit a rational change $b$. The reference
pairing in the frame is perfect and alternating. Its left adjoints and
right adjoint on the generator follow from duality and the reference
actions. Its row evaluated at $a,ax$ equals $g(x)$ by the compatibility
of the extension with the inclusion. Descent of the comparison unit now
gives a rational away frame, and evaluating its pairing yields the rational
identity $g(xb)=H(a,ax)$.

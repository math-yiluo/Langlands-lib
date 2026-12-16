# The two restriction images on a cyclic quartic group

`Langlands.Endoscopy.Parameter.UnitaryExtension.CyclicFour.line` proves
[`LineStatement`](UnitaryExtensionLine.md). Write $W=\langle c\rangle$ of
order four, $d=c^2$ and $H=\{1,d\}$. The character $\chi$ with
$\chi(d)=-1$ gives a line in the twisted restriction image that is excluded
from the ordinary one. This is a finite group example of the
[unitary extension criteria](UnitaryExtension.md).

## The section and its twist

The first component of `trivialSection` is identically $1$, so its
restriction is the trivial line. With $\rho=1$ and $C=1$ both lift
relations reduce to $1=1$ since $\theta(1)=1$. The section itself witnesses
`Extendible`. Applying [`extension`](UnitaryExtensionProof.md) gives both
`ForUnitary` and matrix parity $(-1)^{1-1}=1$ for the restriction.

At each $h\in H$, twisting multiplies the identity matrix by the scalar
$\chi(h)$. This proves equality with `lineRepresentation chi` as homomorphisms.
Since $W$ is abelian and both character values are self-inverse, `chi_conj`
gives $\chi(c^{-1}hc)=\chi(h)^{-1}$. By `chi_square` the other character
condition is $\chi(d)=-1$. Thus the same section witnesses membership in
the twisted image, and [`twistedImage`](UnitaryExtensionTwistedImage.md)
gives matrix parity $(-1)^{1-1}\chi(d)=-1$.

## Why ordinary extension fails

The proof checks the obstruction separately, since exhibiting one parity
alone need not exclude the other. If a line $\rho$ extends, `extension`
provides an invertible Gram matrix $A$ satisfying
$$
A^t = A\rho(d).
$$
The two indices of a one-by-one matrix coincide, so $A^t=A$. Cancelling
$A$ in $\mathrm{GL}_1(\mathbb C)$ yields $\rho(d)=1$. This is the private
lemma `square_eq_one`. For `lineRepresentation chi`, the sole entry on the
left is $\chi(d)=-1$, contradicting the entry $1$ of the identity matrix.

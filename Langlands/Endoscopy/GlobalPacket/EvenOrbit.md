# The even orthogonal orbit coefficient

`Langlands.Endoscopy.GlobalPacket.evenOrbit` proves `EvenOrbitStatement`
from [Blocks](Blocks.md). Let $s$ be a discrete block sum over a number field
with the identity field automorphism and even total degree, as in that
statement. Write $I$ for `s.Index`, $N_i=m_i d_i$ for the degree of a whole
block, and $k=\mathbf F_2$.

The [occurrence coordinates](../Packet/Occurrence.md) express the determinant
of the full group of block signs in additive notation as
$$
D\colon k^I\to k,\qquad D(x)=\sum_{i\in I}x_i(N_i\bmod 2).
$$
`Blocks.evenOrbitCount` counts the elements of $k/\operatorname{im}D$.
The hypothesis on total degree puts this index in the even orthogonal case.
The computation itself only uses the individual block degrees.

* If every $N_i$ is even, every term of $D(x)$ vanishes. By linear map
  extensionality $D=0$, so its range is the zero submodule.
  `Submodule.quotEquivOfEqBot` identifies the quotient with $k$, which has
  two elements.
* Otherwise choose $i$ with $N_i$ odd. On the coordinate vector $e_i$ only
  the $i$th term contributes, giving $D(e_i)=1$. Thus $D(ae_i)=a$ for every
  $a\in k$. Its range is all of $k$, so the quotient has one element.

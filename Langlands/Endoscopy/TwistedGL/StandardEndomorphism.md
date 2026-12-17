# Scalar endomorphisms of a GL standard module

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining
relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3, Lemma 3.1.1 on p. 64, state that the endomorphism
algebra of a standard module is one-dimensional. The argument for
bijectivity in Lemma 3.4.1(3) on p. 70 uses this property of the
source in the top row of Theorem 3.4.2.

`StandardEndomorphismStatement` uses the normalized induction convention
of `NormalizedIntertwining`. Let \(F\) be a p-adic field with compatible
topological data, \(D\) a block shape of positive total rank and
\(\pi_i\) irreducible tempered representations of the block groups.
For complex parameters with
\(\operatorname{Re}s_1\ge\cdots\ge\operatorname{Re}s_r\), put
\[
  I=\pi_1|\det|^{s_1}\times\cdots\times\pi_r|\det|^{s_r}.
\]
The assertion is that each equivariant linear map \(f:I\to I\) has a
unique scalar \(a\in\mathbb C\) with \(f(x)=a x\) for all \(x\).

The strict real exponents in the standard module convention on p. 63
correspond to combining factors of equal real part and absorbing
imaginary twists into the tempered data. Keeping the individual blocks
allows the second order of §3.3 to be used directly, including ties
between different rows. This statement is about the entire induced
representation, which can be reducible. The scalar assertion for maps
from it to its head is recorded separately in `IsStandardProjection`.

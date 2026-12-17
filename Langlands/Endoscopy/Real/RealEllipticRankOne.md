# Rank one homomorphisms in the Clifford spin group

The positive-root index `a` selects \(i=\operatorname{col}(a)\) and
\(j=\operatorname{row}(a)\) from distinct paired planes. The upper root
operator must put coefficient one in entry \((i,j)\) for the convention of
`EllipticPinning.Pinning`. The two opposite lifts of `RealEllipticShear`
give this normalization and provide a direct construction of the whole
rank one homomorphism `EllipticClifford.rootGroup` on complex points.

Write \(e=B_{ij}\) and \(f=B_{ji}\) for the Clifford products `blade`.
The relations \(e^2=f^2=0\), \(efe=e\), and \(fef=f\) are those of the
off-diagonal matrix units. In particular \(ef\) and \(fe\) give the two
diagonal matrix units in their subalgebra. Let the matrix act by the
identity on the complementary idempotent. The resulting formula is
\[
 D\begin{pmatrix}a&b\\c&d\end{pmatrix}
 =1+(a-1)ef+be+cf+(d-1)fe.
\]

Lean proves the multiplication law for right multiplication by an upper
or lower transvection by expanding this expression and reducing products
of the two operators. Induction on products of transvections in
\(\mathrm{SL}_2(\mathbb C)\) then proves the general multiplication law.
The same induction shows that every value occurs as the Clifford component
of a spin lift. The initial cases are precisely the two elementary lifts.
Injectivity of the Clifford component makes the chosen lifts a homomorphism
and identifies the upper and lower lifts individually.

`root_upper` and `root_lower` compute their vector matrices.
Restricting to the simple roots gives `simple`, and `pinned` verifies the
required entry at the upper transvection of parameter one.

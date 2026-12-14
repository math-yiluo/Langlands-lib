# Removing the normalized trace twist on a real block

Fix a block shape \(B\), spectral parameters \(s\), and a block \(p\) of size \(n\). Put \(b=\operatorname{blockHalfExponent}(B,p)\) and \(t=s_p+b\). `realDiagonalBlockCenter` takes a real block central element to ordinary matrix coordinates, shifts the enveloping algebra by the Lie algebra character \(X\mapsto-t\operatorname{tr}X\), then includes the resulting central element in the indicated Levi factor. The sign compensates for the positive trace term of `realDiagonalTrace`.

`RealDiagonalBlockCenterStatement` says that evaluation of this map by the Levi diagonal character at \(\mu\) gives the real paired normalized character with entries
\[
   \mu_{pj}-b-\rho_n(j)-s_p.
\]
This holds for every involutive pairing within the block.

The proof derives the character shift from the defining left ideal of the lower Verma module. The shift fixes each strictly lower generator and takes the diagonal relation for weight \(\lambda-t\) to that for \(\lambda\). Induction on the span transports the whole ideal. Apply this to the relation expressing the action of a central element on the Verma generator, using `eval_gamC_smul_gen`. Since the generator at \(\lambda\) is nonzero, the shifted central polynomial evaluated at \(\lambda\) equals the original one at \(\lambda-t\). `diagonalCenterPolynomial_factor` restricts the variables to the chosen block, and `realPairedCharacterCoordinates` converts this evaluation to the normalized form above.

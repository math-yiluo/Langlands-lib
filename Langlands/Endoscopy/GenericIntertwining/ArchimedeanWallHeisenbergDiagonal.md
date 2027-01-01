# Compact diagonal elements of unitary flag Levis

This calculation supplies the group elements required by `CoordinateAction` from `ArchimedeanWallHeisenbergCoordinates`, leaving their scalar action to be determined. It uses the signed antidiagonal form of `ClassicalForm.unitaryReal` and the matrix description of `ClassicalForm.unitaryLeviEquiv`.

`orbitValue i z j` is the power of $z$ whose exponent counts the occurrences of $j$ in the pair consisting of $i$ and its reverse. It is invariant under reversal. `compactCoordinate_eq` expands the defining cocharacter of the compact coordinate to the diagonal matrix with these entries.

For any reversal-invariant family of unit-length complex entries, `compact_diagonal` constructs a monomial matrix with identity permutation. Conjugate transpose followed by multiplication by the original matrix gives one. In the isometry equation for the signed antidiagonal form, the entries at reversed indices coincide and cancel against their conjugates. Thus the matrix belongs to the real unitary group and to its maximal compact. Its block shape puts it in the Levi of every self-dual flag. The square of every continuous real character there is one on compact elements, proving zero-Levi membership. `compactCoordinate_exists` applies this to the orbit powers when $|z|=1$.

For a standard flag, `compactCoordinate_blocks` computes the general linear and residual unitary matrices of any such element under `unitaryLeviEquiv`. It restricts the diagonal to each set of positions using `QuasiSplitUnitary.Levi.insertBlocks_left` and `insertBlocks_middle` and injectivity of the position maps. This calculation allows blocks of arbitrary size.

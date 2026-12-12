# The rectangular exchange in lower-cell coordinates

For ordered block sizes \(r\) and \(c+r\), split the integration coordinate into a \(c\)-by-\(r\) block \(Y\) and an \(r\)-by-\(r\) block \(g\). Split the target upper coordinate into an \(r\)-by-\(c\) block \(X\) and an \(r\)-by-\(r\) block \(B\). The proof reindexes the product by moving the last \(r\) columns ahead of the first \(r\) and middle \(c\) columns, using the actual unsigned block permutations.

When \(g\) is invertible, `rectangularExchange_mul_lower` factors the exchanged point in the source lower cell. The first Levi block is \(-g^{-1}\). The second Levi block is

\[
\begin{pmatrix}1&Yg^{-1}\\0&1\end{pmatrix}
\begin{pmatrix}1&0\\0&g\end{pmatrix}
\begin{pmatrix}1&0\\X&1\end{pmatrix}w_{c,r}.
\]

The lower coordinate is the column with blocks \(-Yg^{-1}\) and \(B+g^{-1}+XYg^{-1}\), multiplied on the left by \(w_{c,r}^{-1}\). The proof multiplies the blocks in these coordinates. Conversely, an exchanged point in the lower cell has invertible second diagonal block. After the internal permutation is removed its determinant is the determinant of the square pivot, proving `exists_rectangularExchange_pivot`.

The case \(c=1\) gives the matrix exchange in Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), Lemma 4.6.

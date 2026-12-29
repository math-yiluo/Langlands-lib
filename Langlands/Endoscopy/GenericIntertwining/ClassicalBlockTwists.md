# Detection of restricted coroots by signed blocks

`Langlands.Endoscopy.GenericIntertwining.ClassicalBlockTwistsStatement`
supplies the nonzero-weight condition used to study same-Levi normalization
on p-adic classical groups. It is a lattice calculation for the block
parameters of AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3, §1.7, Proposition 1.7.2 and
Appendix A.6, pp. 151–156. The signed coordinates come from the Library's
classical Tits levels and the block descriptions in
`ClassicalWeightDataStatement` and `FullOrthogonalWeightDataStatement`.
The archimedean setting is separate.

Let \(L\) be the indicated Levi datum, \(a\) the indicated level vector,
and \(\ell\) the row labels of its block shape.

| Model | Levi datum | Level vector and row labels |
| --- | --- | --- |
| Split symplectic and odd orthogonal | `BC.level b c` | Its level and `SplitBC.cutLabel b c` |
| Quasi-split unitary | `Unitary.level b c` | Its level and `SplitBC.cutLabel b c` |
| Special even orthogonal | `Even.level s ρ` | Its level and the symplectic cut labels of `cells s` |
| Full even orthogonal | `Even.fullLevel s ρ` | The level of `Even.level (Even.stableFlag s) ρ` and the symplectic cut labels of `cells (Even.stableFlag s)` |

The first two assertions are combinatorial for every family and cut.
The even orthogonal assertions use a p-adic field \(F\), a discriminant
unit \(d\), a characteristic-zero field \(K\) over \(F\), a square root
\(\rho\) of \(d\) in \(K\), and a standard flag \(s\). The stable flag in
the last row erases the wing when the last cut equals \(m\) in dimension
\(2m+2\).

There is a family of integral cocharacters \(w_b\) indexed by the blocks.
For every row \(x\) in block \(b\) and every lattice coordinate \(i\),
\[
 w_b(i)=\mathbf 1_{a_i=-\ell(x)}-\mathbf 1_{a_i=\ell(x)} .
\]
Every \(w_b\) belongs to `L.splitCenter`. For each nonzero \(\beta\) in
the image of `ArthurNormalization.coroots` under `ClassicalWeight.restrict L`,
some \(b\) satisfies \(\beta(w_b)\ne 0\). This is precisely the detection
condition for the block exponents in `PadicSourceGalleryStatement`. It
ensures that each such exponent varies with the complex parameters.
Identifying the block exponents with the characters of the matrix block
valuations is the separate condition `ArthurNormalization.ExponentsMatch`.

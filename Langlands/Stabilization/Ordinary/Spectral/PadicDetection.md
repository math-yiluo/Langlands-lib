# Character detection on the image of local transfer

Arthur, *A stable trace formula I*, §6, pp. 84–85 and 88, uses local
inversion for the individual spectral labels. We give a criterion for
obtaining such an inverse on a finite character block from linear forms
on the stable orbital quotients. For the geometric input the calculation
uses the conditional realization of Mœglin–Waldspurger, *Stabilisation de
la formule des traces tordue*, vol. 1, I.4.11(i), pp. 95–96, in
`SimultaneousTransfer.BranchTransfer`.

Let \(V\) be the Schwartz–Bruhat tests on the inducing group, \(T_i\)
the transfer to the stable quotient \(S_i\) through the source orbital
projection, and \(N\) the common kernel of the finitely many ordinary
characters in `PadicCharacters`. `invisible` is \(T_i N\). Consider
\[
 R: V\longrightarrow\prod_i S_i/T_i N.
\]
`reduce_zero` describes its kernel. For each coordinate the test must
have the same transfer as some member of \(N\). These members can depend
on the coordinate.

For a finite family, `supported_iff` proves that a chosen character
\(T_a^{\mathrm{ord}}\) can be expressed as a sum of stable pullbacks,
each annihilating \(N\), precisely when \(\ker R\subseteq
\ker T_a^{\mathrm{ord}}\). Indeed the range of the algebraic transpose
of \(R\) is the annihilator of its kernel. `dualRows` restricts a preimage
functional to the single coordinates and pulls each restriction back along
the corresponding quotient. The decomposition of a vector in a finite
product into single-coordinate vectors gives the required sum. Conversely,
each supported summand vanishes on \(\ker R\) by `reduce_zero`.
`rows_of_kernel` supplies a finite test inverse for the resulting rows.

`kernel_of_cut` gives a sufficient condition. Assume joint injectivity on
source orbital classes. Suppose a linear operator on these classes kills
the images of \(N\), preserves the kernel of each transfer and has the
chosen character vanishing on all tests it kills. For a test in \(\ker R\),
subtract a possibly different member of \(N\) in each coordinate before
applying the operator. Kernel preservation shows all transfers of the
result are zero. Joint injectivity and the last hypothesis finish the
argument. No idempotence is used.

`branch_rows` obtains injectivity from `BranchTransfer.image` and
determination of the regular matching rows from `normDensity`. The stable
spaces, measured matching and transfer are the local family's top entries.
The matrix data labeling them are supplied separately. The theorem does
not construct the branch data or compatible operator, prove that the
matrix labels realize the chosen charts, or identify arbitrary stable
linear forms with packet characters.

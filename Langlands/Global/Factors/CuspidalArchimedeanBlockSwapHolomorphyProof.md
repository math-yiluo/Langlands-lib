# Cuspidal specialization of archimedean unitary holomorphy

`Langlands.Global.CuspidalPairEisenstein.cuspidalArchimedeanBlockSwapHolomorphy` proves
`CuspidalArchimedeanBlockSwapHolomorphyStatement` from `UnitaryHolomorphyStatement`,
the Library's real and complex formulation of Proposition I.10.

The irreducibility and admissibility theorems of `CuspidalArchimedeanBlockModels` apply
to the input standard blocks. `cuspidalArchimedeanStandardUnitarizable` supplies their
unitary forms using the unitary central characters of the two realizations. It pulls
back the determinant-band Petersson form along each place parameter's embedding.

At a real place, `realGenericStandardUnitaryClassification` gives an equivalent
standard parameter built from unitary discrete blocks and complementary pairs. The
injective standard parameter map into the original irreducible model is nonzero and
has invariant image, so it is surjective.
The proof writes each block of the new parameter as a unitary discrete block with a
real determinant twist \(v\) with \(|v|<1/2\), using \(v=0\) for the singletons and the
two opposite exponents for a complementary pair. `exists_realInducedEquiv` identifies
this twisted parameter with the induction of the corresponding discrete-series
singletons. The inverse of this equivalence followed by the parameter map gives the
product presentation of the original compact-finite model.

At a complex place, `isComplexGeneric_of_hasComplexPlaceParameter` gives genericity
and `complexUnitaryGenericExponentBound` bounds the real part of each exponent by
\(|\operatorname{Re}(z)|<1/2\). The proof retains the weight of each character and changes
its exponent from \(z\) to \(z-\operatorname{Re}(z)\), giving a unitary character.
Twisting by \(\operatorname{Re}(z)\) in the normalization \(|\cdot|_{\mathbf C}=\|\cdot\|^2\)
recovers the original inducing character. The inverse of the equivalence given by
`exists_complexInducedEquiv` gives the product presentation.

Every inducing factor in these presentations serves as its own segment quotient
\(J(\delta,0,0)\), by `isSegmentQuotient_self_zero`. The proof takes the minimum of \(1\)
and the finitely many \(1-2|v|\) from the two presentations. This minimum is positive
and satisfies the bound in `UnitaryHolomorphyFor`. There is a single ordered pair
of distinct indices \(0<1\). Applying the real or complex half of
`UnitaryHolomorphyStatement` gives the asserted holomorphy and nonvanishing for every
additive character scaling and every point in the stated half-plane.

## Sources

- Mœglin and Waldspurger give the holomorphy and nonvanishing criterion in Proposition I.10
  and discuss the Whittaker case in I.11. The singleton segment is the case \(a=b=0\)
  of the segment quotient in I.5.
  [*Le spectre résiduel de GL(n)*, §I.5, p. 612, §I.10, pp. 639–640, and §I.11, p. 640](https://www.numdam.org/articles/10.24033/asens.1595/).
- Badulescu and Renard describe the generic unitary inducing data used by the real
  classification. [*Unitary dual of GL(n) at archimedean places and global Jacquet–Langlands
  correspondence*, §§7–8, Theorems 8.1 and 8.2, p. 1131, and §9.2, Proposition 9.4, pp. 1132–1133](https://doi.org/10.1112/S0010437X10004707).
- The Library's complex exponent bound uses the signature comparison under induction and
  the adjacent spherical intertwiners of Vogan's proof.
  [*The unitary dual of GL(n) over an archimedean field*, Definition 2.3
  and (2.2), pp. 451–452, Proposition 10.5, p. 476, and Theorem 11.5(f–h), p. 479](https://doi.org/10.1007/BF01394418).
- Getz and Hahn describe the unitary archimedean factors of cuspidal automorphic
  representations and their local Whittaker models.
  [*An Introduction to Automorphic Representations*, paragraph before Theorem 11.3.6,
  p. 298, §11.4 after (11.14), pp. 300–301, and (11.16)–(11.17) and Proposition 11.4.2,
  pp. 301–302](https://doi.org/10.1007/978-3-031-41153-3).
- The compact-finite formulation of a unitary form follows Knapp and Vogan.
  [*Cohomological Induction and Unitary Representations*, (0.5), p. 6, and Theorem 0.6(a),
  p. 7](https://www.math.stonybrook.edu/~aknapp/books/kv.html).

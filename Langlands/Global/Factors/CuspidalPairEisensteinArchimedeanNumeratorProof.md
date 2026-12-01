# The archimedean numerator of the cuspidal-pair Eisenstein open-cell integral: proof

## Statement proved

`Langlands.Global.cuspidalPairEisensteinArchimedeanNumerator :
CuspidalPairEisensteinArchimedeanNumeratorStatement.{u}` proves the Library statement
`Langlands.Global.CuspidalPairEisensteinArchimedeanNumeratorStatement` of
[CuspidalPairEisensteinArchimedeanNumeratorStatement](CuspidalPairEisensteinArchimedeanNumeratorStatement.md).
The statement and its universe `u` are unchanged.

Take a number field \(F\) with compact `AdeleQuotient F` and two actual cuspidal realizations
`T`, `T'` of \(\mathrm{GL}_{r+1}\) and \(\mathrm{GL}_{t+1}\) with unitary central characters. Let
\(\psi\) be a standard additive character. The theorem gives **one** finite set \(S_1\) of
finite places, chosen before \(s_0\), with the following property. For every \(s_0\) with
\(\operatorname{Re}s_0=0\) there are three data:

- a section \(\varphi\) with `IsSection T T' φ` and `IsSphericalSectionOutside T T' S₁ φ`;
- a function \(c\), meromorphic on \(\mathbb C\), analytic at \(s_0\) and with \(c(s_0)\neq0\);
- a real \(\sigma\).

For \(\operatorname{Re}s>\sigma\), the integrand `archimedeanOpenCellIntegrand ψ φ s` is
integrable for `archimedeanOpenCellHaar F r t`, and
\(c(s)=\) `archimedeanOpenCellIntegral ψ φ s`.

## Proof

The Lean proof is the single term

```
cuspidalPairEisensteinArchimedeanJacquetReduction cuspidalPairEisensteinArchimedeanJacquet
```

and combines the following two results.

1. **The archimedean Jacquet integral.** The module
   `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetProof` proves
   `Langlands.Global.cuspidalPairEisensteinArchimedeanJacquet :
   CuspidalPairEisensteinArchimedeanJacquetStatement.{u}`; see
   [its page](CuspidalPairEisensteinArchimedeanJacquetProof.md). Take any finite \(S\) for
   which the archimedean Whittaker spaces `whittakerSpace T ψ hψ S` and
   `whittakerSpace (dualRealization T') ψ hψ S` at finite identity are nonzero. At every
   \(s_0\) with \(\operatorname{Re}s_0=0\), this theorem supplies a smooth compact-finite section
   \(f\) of \(\mathrm{GL}_{r+t+2}(F_\infty)\). The normalized slices of \(f\) lie in the product
   span of these spaces. The theorem also supplies \(c\) and \(\sigma\) as above, for which
   `jacquetIntegrand ψ f s` is integrable with integral \(c(s)\) when
   \(\operatorname{Re}s>\sigma\). This integrand uses the same Weyl representative, height,
   additive phase and Haar measure as the archimedean open-cell integrand.
2. **The finite-place lifting.** The module
   `Langlands.Global.Factors.CuspidalPairEisensteinArchimedeanJacquetReduction` proves
   `Langlands.Global.cuspidalPairEisensteinArchimedeanJacquetReduction`, the implication
   `CuspidalPairEisensteinArchimedeanJacquetStatement.{u} →
   CuspidalPairEisensteinArchimedeanNumeratorStatement.{u}`; see
   [its page](CuspidalPairEisensteinArchimedeanJacquetReduction.md). The proof proceeds in the
   following steps.
   - **Choosing \(S_1\).** `exists_coefficient_ne_zero` chooses cusp vectors \(x_0\) of `T` and
     \(y_0\) of `dualRealization T'` with nonzero archimedean Whittaker coefficient at finite
     identity. By `exists_isSphericalOutside`, they are spherical outside finite sets
     \(S_x\), \(S_y\). Then \(S_1=S_x\cup S_y\) is chosen before \(s_0\), and both Whittaker
     spaces for \(S_1\) are nonzero.
   - **Expanding the slices.** At a given \(s_0\), the Jacquet theorem for \(S_1\) supplies
     \(f\), \(c\) and \(\sigma\). `IsInducedSection.exists_sliceExpansion` (module
     `CuspidalPairEisensteinArchimedeanJacquetSlice`) expands all compact slices of \(f\) with one
     finite family of cusp-vector pairs \((x_i,y_i)\), each spherical outside \(S_1\).
   - **The finite level.** `commonStabilizer` (module
     `CuspidalPairEisensteinArchimedeanJacquetClosure`) gives two open finite stabilizers. They
     contain the local integral groups outside \(S_1\). `exists_cutoffLevel` (module
     `CuspidalPairEisensteinArchimedeanJacquetLevel`) builds one open finite level \(J\), integral
     and full outside \(S_1\), whose Weyl-conjugate parabolic part fixes every \((x_i,y_i)\).
   - **The lifted section.** For each \(i\), the cut-off datum is a compact Levi average of the
     scalar datum. It is supported on compact arguments whose finite component lies in
     \(Q\,w_f\,J\), where \(Q\) is the finite integral parabolic and \(w_f\) the finite Weyl
     representative. `cutoffSection` (module `CuspidalPairEisensteinArchimedeanJacquetSection`)
     extends it to an adelic section. The modules `CuspidalPairEisensteinArchimedeanJacquetDatum`,
     `...Averaging`, `...Compact`, `...Expansion`, `...Finite` and `...Cutoff` construct this
     datum. The sum \(\varphi\) of these sections
     satisfies `IsSection T T' φ` and `IsSphericalSectionOutside T T' S₁ φ`, by
     `isSection_sum` and `isSphericalSectionOutside_sum`.
   - **Matching the integrands.** `archimedeanOpenCellIntegrand_cutoff_sum` (module
     `CuspidalPairEisensteinArchimedeanJacquetIntegrand`) proves the pointwise equality
     `archimedeanOpenCellIntegrand ψ φ s = jacquetIntegrand ψ f s`. The equality therefore
     transfers integrability and the integral value for the same Haar measure. The reduction
     returns the same \(c\) and \(\sigma\).

The finite-place lifting in the reduction does not use the hypotheses
\(\operatorname{Re}s_0=0\) or unitarity of the central characters. It passes them unchanged to
the Jacquet theorem.

## Provenance

The analytic content is the archimedean part of the proof of Theorem 5.1 in F. Shahidi, *On
certain L-functions*, Amer. J. Math. 103 (1981), pp. 351–352 (PDF pp. 56–57). There Shahidi
fixes a finite set \(S\) of places, containing the archimedean ones, outside which the data are
unramified. For a factorizable section he writes the Fourier coefficient of the Eisenstein
series as a product of local Whittaker functions over all places, and then studies the
archimedean factors. At an archimedean place the local factor converges absolutely for
\(\operatorname{Re}s\) large, because the corresponding intertwining integral dominates it. In
that range it agrees with the Jacquet integral of the representation induced from the
archimedean components. It continues analytically by Proposition 3.2, p. 333 (PDF p. 38), which
applies to general linear groups by the example after Theorem 4.1, p. 344 (PDF p. 49). At every
place of \(S\), finite places included, p. 352 chooses local vectors whose Whittaker functions
do not vanish at the identity. Proposition 3.2 of the 1981 paper is taken from F. Shahidi,
*Whittaker models for real groups*, Duke Math. J. 47 (1980), Proposition 3.2 with Lemma 3.1 and
Corollary 3.2, pp. 120–121 (PDF pp. 22–23).

The finite-place part of the Lean proof is a construction of the Library and differs from
Shahidi's argument. It does not factor the global Whittaker coefficient into local Whittaker
functions. The finite set \(S_1\) comes from two cusp vectors with nonzero archimedean
Whittaker coefficient at finite identity and is fixed before \(s_0\). The statement
`CuspidalPairEisensteinArchimedeanNumeratorStatement` evaluates the global open-cell integrand
at the adelic points \((X,0)\), with archimedean component \(X\) and finite components \(0\);
this restriction is part of the Library's formulation. Compact Levi averaging and the cut-off on
the finite Weyl double coset lift every smooth compact-finite section of
\(\mathrm{GL}_{r+t+2}(F_\infty)\) to an adelic section of the cuspidal pair, spherical outside
\(S_1\), when the section's normalized slices lie in the product span of the archimedean
Whittaker spaces of `T` and `dualRealization T'` at finite identity. At the points \((X,0)\) the
integrand of the lift equals the archimedean Jacquet integrand, with no finite local factor, so
nonvanishing at \(s_0\) comes from the archimedean Jacquet theorem alone. The lift is derived
from the normalized compact picture of induced sections and the Levi Whittaker laws. The pages
of the helper modules give its details.

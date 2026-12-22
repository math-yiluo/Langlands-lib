# Real orbital transfer from upper triangular integrals

For a real spin cover $D$ of $\mathrm{GL}_m(\mathbb R)$,
`RealSpinCover.IsAbelPair` relates a compactly supported continuous
orthogonal-biinvariant function $f$ to a compactly supported continuous
positive spin radial function $u$. Write $B(t,z)$ for the upper triangular
matrix with diagonal $e^{t_i}$ and strict upper entries $z$, and
$\widetilde B$ for its lift by the triangular section. The required identity
for every real log diagonal $t$ is
$$
 \sqrt{\left(\prod_i e^{t_i}\right)^{m-1}}
 \int f(B(t,z))\,dz = \int u(\widetilde B(2t,z))\,dz.
$$
Both integrals use Lebesgue measure in the strict upper entries. This
condition comes from `exists_abel_spinPower`. In `exists_isAbelPair_powers`
the change to entry coordinates uses `abel_eq_integral_entry`. Induction
preserves biinvariance by left translation in the convolution integral and
right invariance of the inner factor. The spin powers use a single positive
scale for all radii and power indices.

At a real place of a number field, `KPTraceCoverData.RealAbelTransfer` asks
that each such pair for the arithmetic double cover satisfy `RealScalarMatch`
after transport of the linear argument. It quantifies over rational $x$
with regular elliptic square and a complex diagonalization of $x$ which
specifies `kpTraceArchStarSign`.

`admitsDoubleMatch_of_abelTransfer` proves the implication from this local
condition to `AdmitsDoubleMatch`. The arithmetic projection has finite
kernel. Right invariance of Haar measure on real general linear groups thus
passes to the cover via its open projection. Apply the pair identity to the
powers, invoke the assumed transfer, and use `exists_realAveragedMatch` for
the central averages. Its positive constant rescales the whole family and
preserves the cover input and power conditions. The orbital implication
itself remains a hypothesis here.

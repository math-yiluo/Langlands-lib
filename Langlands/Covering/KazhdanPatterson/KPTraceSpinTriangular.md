# Normalized spin lifts on real triangular matrices

`realTriangularMatrix a z` has fixed diagonal $a$ and strictly upper entries
$z$ in the coordinates `UpperEntryPair`. For $a_i>0$ the orthogonal polar
factor admits a continuous spin lift $s(z)$ normalized by $s(0)=1$.
`IsSpinTriangular` records these conditions and `exists_spinTriangular` proves
existence. The determinant is the product of the diagonal entries, so the
polar factor is continuous and special orthogonal. At the diagonal matrix it
is the identity. The lifting theorem for covering maps applies on the real
vector space of entries above the diagonal.

The coordinate permutation `realMergeRow` joins the upper entries of a
smaller triangular matrix with its new first row. It is continuous with
continuous inverse and preserves Lebesgue measure. The indexing argument
splits the positions according to whether the row index is zero, as for
complex entries in `KPArchTriangularIntegral`. The matrix in these coordinates
is exactly `realExtendRow` of the smaller triangular matrix.

Fixing the lower entries $z$ gives `IsSpinTriangular.row`, a lift of the
row family. For a normalized lift $s'$ on the smaller triangular slice,
`IsSpinTriangular.zero_row` proves

$$s(\operatorname{realMergeRow}(z,0))=\operatorname{realSpinBlock}(s'(z)).$$

The lower block is invertible. Its complexification has positive singular
squares, giving real singular frames by `exists_realSingularFrames`. The
zero-row polar formula in these frames identifies the two projections. The
lifts agree at zero and the lower parameter space is connected, so uniqueness
of lifts gives equality throughout.

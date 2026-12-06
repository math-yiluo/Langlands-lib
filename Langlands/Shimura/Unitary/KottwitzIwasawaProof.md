# Iwasawa exponents at the hyperspecial levels

`Langlands.Shimura.KottwitzLocal.iwasawaExponentsExistence` proves
`IwasawaExponentsExistenceStatement` for a unitary similitude chart of
rank \(n>0\) at a prime \(p\) where \(K\) is unramified. It treats the
base chart level and the integral level over each unramified Frobenius
extension. For each left coset \(gJ\) it gives the unique cocharacter
admitting a representative \(tu\), where \(t\) is the prescribed diagonal
cocharacter point and \(u\) is upper unipotent. Cartier states the
Iwasawa decomposition \(G=PK\) for a special good maximal compact
subgroup in *Representations of p-adic groups: a survey*,
Corvallis, Part 1 (1979), §3.5, p. 140. Here the factorization is
proved by integral matrix reduction in the geometric coordinates of
the unitary similitude chart.

For the geometric matrix lemmas, \(E\) acts on \(A\) through \(K\).
The involution is linear for this action because it acts on \(K\) by
CM conjugation, which fixes \(E\). The rational involution and the
matrix coordinates agree under this choice of action, so the exponent
function and its characterization carry over to the original chart.

Under the same hypotheses on \(n\) and \(K\), the construction treats
any finite coefficient field whose embedded image is fixed by inertia.
An integral right correction gives an upper triangular point in the
original coset. Its diagonal coordinates and multiplier are nonzero
and belong to the relevant labelled composita. Since \(K\) is
unramified at \(p\), inertia fixes the image of the completion of \(K\)
at each labelled place. It also fixes the embedded coefficient field,
so each compositum has ramification index one. The norms of the
diagonal coordinates and the multiplier are therefore integral powers
of the norm of \(p\). Diagonal normalization constructs \(t\) and \(u\)
in that coset.

For uniqueness, positive rank supplies a diagonal index. The exponent
at that index and the exponent at the reversed index for the conjugate
CM label sum to the multiplier exponent. Choosing the cocharacter for
every coset and using uniqueness gives the characterization required
by `IwasawaExponents`.

For `BaseField p`, the embedding identifies the coefficients with the
base scalars, and `integralLevel_base` identifies the geometric integral
level with the chart level. For a `FrobeniusExtension p r`, the
ramification index one condition gives inertia fixation of its
embedded field, so the same construction applies to the integral
level specified in the statement.

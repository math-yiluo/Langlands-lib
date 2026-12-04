# Assembling Harris stable-class measures from placewise conjugacy data

## Source

R. Kottwitz, *On the λ-adic representations associated to some simple
Shimura varieties*, Invent. Math. 108 (1992), 653–665, Lemma 3.1, printed
p. 659 (PDF p. 7); registered as `kottwitz-1992-lambda-adic-simple-shimura`,
SHA-256 `749af5541a59187e6f9d1089dec9a0e591a2059173da739c7384ff3a7d0dd799`.
[Original article](https://doi.org/10.1007/BF02100620)

Lemma 3.1 starts from an arbitrary semisimple element \(\gamma\) of
\(G(\mathbb R)\). The stable orbital integral is a signed sum of ordinary
orbital integrals over the real conjugacy classes in the stable class of
\(\gamma\). For elliptic \(\gamma\) it equals the coefficient trace times
\(e(I)\), divided by the volume of \(A_G(\mathbb R)^0\backslash I(\mathbb R)\).
Here \(I\) is the inner form of the centralizer of \(\gamma\) that is
anisotropic modulo the positive split centre \(A_G(\mathbb R)^0\). The formula
needs compatible Haar measures on the real centralizers and on \(I\). This page
constructs these measures for every semisimple class in the form that the
Library's `StableClassMeasures` records. The singular case of the formula, which
Kottwitz obtains through Shelstad's limit, is not proved here.

## The normalization

The Library fixes the measures as in `HarrisKottwitzRealTests`. The real trace
pairing
\[
 B(X,Y)=\sum_{\tau:E\to\mathbb R}\operatorname{Re}\operatorname{Tr}(X_\tau Y_\tau)
\]
is restricted to the skew-adjoint Lie centralizers, with the positive split
direction removed by working in the norm-one section \(G_1\).
`HasTraceDensity` prescribes the absolute determinant density
\(c\sqrt{|\det B(b_i,b_j)|}\) at the identity in exponential coordinates, with
one positive factor \(c\) shared by the whole stable class and its compact
inner form. The construction here takes \(c=1\):

- on the real slice centralizer \(H_\delta=G_1\cap G_\delta(\mathbb R)\) of
  each representative \(\delta\), a two-sided Haar measure with trace density
  scale one (`nonempty_normalized_orbitalMeasures`);
- on \(H_\delta\backslash G_1\), the Weil quotient measure compatible with the
  given ambient Haar measure \(\mu\) on \(G_1\) and the centralizer measure;
- for elliptic \(\gamma\), on the centralizer of a point of the product of
  definite unitary groups with the same placewise characteristic polynomials
  as the normalized \(\gamma\), a Haar measure with trace density scale one
  and positive finite total mass (`nonempty_normalized_compactFormMeasure`).
  This compact group is the Library's model of
  \(A_G(\mathbb R)^0\backslash I(\mathbb R)\), and its total mass is the volume
  in the elliptic formula.

Because the trace pairing on corresponding complexified blocks is preserved by
the inner identifications, the same scale on both sides makes the real and
compact measures compatible in Kottwitz's sense.

## The enumeration

The placewise matrix coordinates come from the actual real points.
On the complex matrix conjugacy class of a semisimple point,
the normalized Hermitian forms in eigenvalue coordinates give finite
sign codes. The multiplier is constant on the stable class. Equal
codes give a signature-unitary conjugator at each place
(`isConj_of_placewise_signatureUnitary`). The tuple
of these conjugators maps back to a real similitude of multiplier
one, which conjugates the original points. The resulting finite
ordinary-conjugacy quotient supplies the representatives
(`exists_stableClass_representatives`): they lie in the stable class, are
pairwise not conjugate, and meet every real conjugacy class of the stable
class.

## The measure package

`nonempty_stableClassMeasures_of_representatives` constructs the
Harris measure package at scale one from such an enumeration. Complex
matrix conjugacy preserves semisimplicity on the class, so each representative
is semisimple and receives the orbital measures above; an elliptic class also
receives the compact-form measure.
`harrisKottwitzStableClassMeasures` applies this construction for every
semisimple point and every ambient Haar measure on \(G_1\). Its statement
`HarrisKottwitzStableClassMeasuresStatement` is the measure-existence conjunct
of `HarrisKottwitzRealTestsStatement`.

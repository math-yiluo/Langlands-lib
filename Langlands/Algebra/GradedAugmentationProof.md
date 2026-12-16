# Graded equivariance of the augmentation construction

`Langlands.Algebra.gradedAugmentation` proves `GradedAugmentationStatement`.
The argument below gives the representation calculation suggested by Ngô,
*Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111 (2010),
Lemma 7.4.11 and its proof on pp. 121–122.
The complement realizes the quotient by augmentation multiples inside
\(M\). The tensor identities hold for any multiplication map as in the
statement. The passage to an isomorphism for a free fibre and the comparison
with local systems are separate questions.

## The negative part

Put \(B_k=\sum_{i<k} A_i\). The inequality
\(B_k B_l\subseteq B_{k+l-1}\) follows by multiplying homogeneous elements
and taking spans. There are no positive degrees, so \(A=B_1\) and
\(J=B_0\) is a two-sided ideal. Inductively \(J^n\subseteq B_{1-n}\), which
vanishes for large \(n\) by the lower bound on the grading.

Each element \(a\) of \(A\) is congruent to a scalar modulo \(J\). Lean proves
existence by induction on sums of homogeneous elements. The projection to
degree zero kills \(J\) and fixes the scalars, so the scalar is unique.
In `scalar_augmentation`, uniqueness gives the algebra map laws. For example,
if \(a\equiv c\) and \(b\equiv e\) with \(c,e\) scalar, then
\(ab-ce=(a-c)b+c(b-e)\) belongs to \(J\). The resulting augmentation has
kernel exactly \(J\).

## Splitting in each degree

The action of the group preserves \(J\), hence also \(N=JM\) by compatibility.
Expanding \(J\) and \(M\) by degree expresses \(N\) as the sum of the spaces
\(A_i M_j\) with \(i<0\). Each lies in \(M_{i+j}\), so every homogeneous
projection preserves \(N\).

For each \(k\), pull \(N\) back along \(M_k\hookrightarrow M\), use
semisimplicity in \(M_k\) to take a complementary subrepresentation, and map
it back into \(M\) as \(V_k\). The sum \(E=\sum_k V_k\) is invariant. Its
projection to degree \(k\) lands in \(V_k\). Thus \(E\) is homogeneous and
an element of \(E\cap N\) has every component in \(V_k\cap N=0\), so vanishes.
The sum \(E+N\) contains every \(M_k\), hence is all of \(M\).

## Multiplication

On pure tensors the given action law gives equivariance for the diagonal
action. Additivity extends this identity to the tensor product. For the
degree calculation, multiplication sends the span \(T_k\) of homogeneous
pure tensors of total degree \(k\) into \(M_k\). Conversely, the projection of
any value of multiplication into \(M_k\) belongs to \(\mu(T_k)\). To see this,
`graded_image` reduces to pure tensors, expands the algebra factor by degree,
and expands the generator in its finitely many nonzero components. Each
component is still in \(E\). The projection kills all products whose degrees
do not sum to \(k\), and the remaining products are values on \(T_k\). Applying
this to an image element already in \(M_k\) gives the reverse inclusion.

# Split even orthogonal flags with a maximal isotropic step

For the split form of dimension \(2m+2\) over \(\mathbb R\) or
\(\mathbb C\), choose the maximal isotropic space spanned by the first
\(m+1\) coordinate vectors. Start with common flag dimensions `c` at
most \(m\) and append \(m+1\), forming `c.finish`. The labels are those
of `cutLabel .sp c.finish`. We construct this completion in the antidiagonal
matrix coordinates of AGIKMS, Appendix A.3, pp. 140–141.
The choice of `.sp` here specifies the size and reversal of the
index set. The ambient groups in the conclusion are orthogonal.

`specialWingEquiv` and `fullWingEquiv` are topological group
isomorphisms from
\[
    \prod_{k\in\mathrm{ends}(c.\mathrm{finish})}
        \mathrm{GL}_{\mathrm{width}(k)}(K)
\]
to the Levi subgroups of the corresponding `specialFlag` and
`orthogonalFlag`. Both maps give `wingMatrix` in ambient coordinates.
It acts by the specified matrices on the first half and the inverse
transposes in the paired coordinates. The last block has width
\(m+1-c.\mathrm{last}\), including width one when the flag already
contained the \(m\)-dimensional step.

## The completed flag and the full orthogonal convention

`fullWingEquiv` targets the split centralizer of the chosen completed
flag in the full orthogonal group. Every matrix in the image has
determinant one. The distinction from the inducing Levi in AGIKMS
§§1.2 and 2.5 depends on whether the maximal isotropic step is essential.

* If \(c.\mathrm{last}<m\), the completion is essential. The middle
  reflection exchanges the two choices and the connected parabolic is
  unstable under the reflection. The product above gives the inducing
  Levi for this completion.
* If \(c.\mathrm{last}=m\), including \(m=0\), the connected parabolic
  is stable. The convention of AGIKMS §1.2, p. 17, takes
  \(M=M^\circ T\), adjoining the middle reflection of Appendix A.3.
  In these coordinates it exchanges the middle two axes. It has
  determinant \(-1\) and does not preserve the chosen half. The last
  \(\mathrm{GL}_1\) in this chart gives the split \(\mathrm{SO}_2\)
  acting on the middle plane. The full inducing Levi has a residual
  \(\mathrm O_2\), as in the proof of AGIKMS Lemma 1.7.1, p. 24.
  Its product description uses the flag before completion with the
  reflection retained.

The stability criterion is established in
`EvenOrthogonalParabolicComponentProof`. The representation-theoretic
use of the product is described in AGIKMS §2.5, p. 44.

## Derivation

The computation uses the block positions, labels and matrix homomorphism
of `SplitBCLeviProof`. The residual coordinate set is empty, so no label
is zero. The sign in the symplectic Gram matrix is constant on each
label. In the formula for the twisted inverse transpose, the two signs
therefore cancel for equal labels. For different labels the corresponding
inverse entry is zero. This identifies the two twisted inverse transposes
on the block diagonal subgroup.

`wingMatrix_mem` deduces preservation of the split symmetric form
from the symplectic block formula. The determinant is one since the
determinant of the paired blocks cancels and the remaining matrix is
the identity. Conversely, a block diagonal isometry of the symmetric
form is symplectic, so the block extraction and reconstruction formulas
apply. The matrix on the empty index set is uniquely determined.
The forward map is continuous by continuity of the block construction,
and the inverse reads submatrices of the matrix and its inverse.
Finally `special_levi` and `orthogonal_levi` identify the flag Levi
subgroups with these block diagonal subgroups. For the completed labels the residual
plane condition in `orthogonal_levi` is impossible since all labels are
nonzero. This calculation concerns the centralizer alone.

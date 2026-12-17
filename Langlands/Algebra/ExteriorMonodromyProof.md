# Exterior monodromy and the augmentation argument

`Langlands.Algebra.exteriorMonodromy` proves
`Langlands.Algebra.ExteriorMonodromyStatement`. It implements the
representation step of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Lemma 7.4.11, printed pp. 121–122, in the exterior algebra case
used on p. 130 in the proof of Proposition 7.7.4. The group here is
abstract. The conclusion concerns the representation on a fibre.

## The grading and the group action

Give \(A=\Lambda_F V\) the grading \(D_{-p}=\bigwedge^p V\) for
\(p\ge 0\) and \(D_i=0\) for \(i>0\). Independence and generation
follow from the usual exterior grading by reindexing. Multiplication
respects the new grading, and \(D_0=F\cdot 1\). The dimension formula
\(\dim_F\bigwedge^p V=\binom{\dim_F V}{p}\) gives the lower bound
\(-\dim_F V\) on nonzero degrees.

Functoriality gives an algebra automorphism on \(A\) from each group
element acting on \(V\), with inverse induced by the inverse group
element. These maps preserve each exterior power. Equivariance of the
module action follows by induction on the exterior algebra, starting
with scalars and generators and passing to sums and products. To check
degrees, the proof uses induction on membership in a power of the
subspace of generators. A scalar preserves \(M_k\). If \(b\) sends
\(M_k\) into \(M_{k-p}\), then \(\iota(v)b\) sends it into
\(M_{k-p-1}\) by the hypothesis on \(v\). The property is closed
under addition within each power.

## The space of generators

Apply `Langlands.Algebra.gradedAugmentation` to these data. The
augmentation ideal \(J=\bigoplus_{i<0}D_i\) is nilpotent. Semisimplicity
in each degree yields a homogeneous subrepresentation \(E\) complementary
to \(JM\). Thus \(E\) represents the quotient \(M/JM\) inside \(M\), as
in the splitting on p. 122. Freeness implies projectivity, so
`Langlands.Algebra.augmentationFree` gives an \(A\)-linear isomorphism
\[
\mu:A\otimes_F E\longrightarrow M,\qquad a\otimes x\longmapsto ax.
\]
This argument requires no finite rank hypothesis on \(M\).

The compatibility conclusion of `gradedAugmentation` applies to this
map because of its values on pure tensors. It gives equivariance for
the diagonal action and identifies the image of the tensor degree \(k\)
with \(M_k\cap\operatorname{range}(\mu)=M_k\) by surjectivity.
The lemma `tensor_degree` identifies the two descriptions of this tensor
space. For \(a\in D_i\) and \(x\in E\cap M_j\) with \(i+j=k\), a positive
\(i\) contributes only the zero tensor. Otherwise \(i=-p\) for a natural
number \(p\), so \(a\in\bigwedge^p V\) and \(j-p=k\). Conversely each
such exterior tensor occurs by taking \(i=-p\).

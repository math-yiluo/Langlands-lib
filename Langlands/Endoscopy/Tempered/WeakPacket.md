# Component signs and combined packet characters at repeated real places

`WeakGlobalization.WeakPacketStatement` gives two consequences of sign
presentations. The global component group identifies uniquely with the one
at the distinguished place by matching multiplicity determinants. Every
character of the global group is a product of restrictions of packet labels,
one label at each auxiliary place, under the explicit hypotheses in
`Signs.Repetition`. Apply this to the Levi in both series and also to the
ambient group in the unitary case.

## The common presentation

The finite index set $I$ lists distinct simple blocks. A good block of
positive multiplicity has orthogonal multiplicity group, with determinant
recorded by a bit. Connected factors supply no coordinate. For special
orthogonal dual groups the sum of the bits weighted by the dimensions of
the blocks must vanish in $\mathbf F_2$. These conditions define `raw`.
A scalar minus sign has bit $m_i\bmod 2$ on an active block of multiplicity
$m_i$, giving the vector `z`. A `Presentation` is a surjective linear map
from `raw` with kernel exactly the scalar vectors in `raw`. This intersection
matters in odd orthogonal dimension. The residual classical factor uses
multiplicities $m_i\bmod 2$, as the other copies form pairs in general
linear factors with connected centralizer.

The identification requires this description on both sides, including the
same dimensions, multiplicities and good types. Indeed the two projections
induce isomorphisms out of a common quotient. Their compatibility on `raw`
determines the isomorphism uniquely. There is no premise giving a map
between the two component groups.

## Local rows and packet labels

`RealPacket` includes the localization map and a label for each packet
member. A bit evaluates as $(-1)^b$. `Repetition` uses a finite set of base
places. A row at a place is a set of parents of one local good block, each
contributing once. Its determinant bit is the sum of their bits. The
`scalar` premise only requires the necessary equations for an element
restricting to zero modulo the local center. All rows at the same place
use a common scalar. No relation between the scalars at different places
is presumed.

The choice of rows includes a singleton for each active index. Also, any
two distinct indices with $z_i=z_j=1$ must occur at some one base place
as two singletons or as one row $\{i,j\}$. In the unitary setting, disjoint
regular angular characters supply singletons simultaneously. In the
orthogonal and symplectic setting, use disjoint regular planes for blocks
of higher degree and marked sign lines for degree one. Singletons for the
higher degrees and the marked lines at their respective places also handle
mixed pairs. For two lines one can prescribe a further place with the same
sign on both lines and the other sign on all remaining lines, provided the
other constituents allow that row. The actual row condition includes any
contributions of lines inside larger blocks.

This last condition is a strengthening of the auxiliary prescriptions in
Arthur (6.3.6). It makes the argument with the central quotient explicit.
For instance, for four lines of multiplicity one with the determinant
constraint, a singleton and its complementary triple have equal row sums
on every admissible vector. These two sums alone agree with some scalar
at that place even for the vector $(1,1,0,0)$. Letting the singleton vary
still allows a different scalar at each place. The extra rows avoid that
loss of information. Existence of compatible globalizations with the
required rows and central characters is left open.

## Reduction to finite linear algebra

Assume separation by the local labels at the base places, as supplied by
generation of the local character groups. An element killed by all their
pullbacks has zero restriction at every base place. Lift it to `raw`.
Singletons force zero on the coordinates with $z_i=0$. Either alternative
in the pair condition forces equality of the two bits where $z_i=z_j=1$.
Thus the lift is a single scalar times `z`, including when `z` vanishes.
This gives joint separation after taking the quotient.

Consequently the pullbacks span the global dual. Over $\mathbf F_2$ a
linear combination selects a subset of the base labels. `copy` allocates
a distinct place to each possible base label, with `same` providing a
member there of equal pullback. Use those members for the selected labels
and the assumed trivial pullbacks everywhere else. This is the role of
repetition of the archimedean data upon enlargement of the field. The
statement requires neither a bijective local parametrization nor a prior
surjectivity assertion for the global product. It leaves the local packet
facts and the realization of the repeated data as inputs.

## Sources

* J. Arthur, `arthur-2013-endoscopic-classification`, SHA-256
  `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`,
  pp. 306–307 Lemma 6.1.2 and pp. 319–326 Proposition 6.3.1, especially
  (ii), (iii)(a) and (6.3.6)–(6.3.8).
* C. P. Mok, `mok-1206-0882-v5`, SHA-256
  `48be19203a9dc55ffc6df58f68e391490c8411afb0af6d72aa7edb8c5d6136df`,
  pp. 197–200 Proposition 7.3.1, especially (ii), (iii)(a), (7.3.7)–(7.3.9)
  and the use of Proposition 7.1.4 on p. 199.

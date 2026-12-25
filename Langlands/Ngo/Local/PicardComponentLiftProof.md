# A lattice section from the normalized Picard map

`picardComponentLift` proves `PicardComponentLiftStatement`. The lattice
is $\Lambda=\mathbb Z^n$, written multiplicatively and lifted to the
universe of $K$, where $n$ is the rank of the valuation lattice of the
normalized model of the local regular centralizer.

## A surjection onto a discrete lattice

Commutativity and smoothness of the regular centralizer, the adjoint
representation, the characteristic map and the Kostant section are
fields of the comparison `c`. With good characteristic and generic
regularity they give `DiscPicardResult` by `discPicard_of_factorization`,
which takes the Library theorems `cameralPicard`,
`regularCentralizerComparison`, `cameralComparison` and
`cameralFactorization` as inputs. Its `CameralPicardResult` contains
`HasNormalizedPicard`. This provides a smooth affine commutative model
$H$ of the normalized fixed Weil group, the comparison morphism $f$ from
the local centralizer $J$ to $H$, the property `PicardQuotient f`, and a
valuation onto $\mathbb Z^n$ satisfying `ValuationTopology`. The same
result gives a presentation $U$ of the affine Grassmannian of $H$ with
finite type stages. For this $U$, `ValuationTopology` gives an
isomorphism of topological groups $e$ from the $K$-points of the Picard
functor of $H$, with the geometric topology of $U$, to $\mathbb Z^n$ with
the discrete product topology.

By `PicardQuotient f`, the induced map $p$ on $K$-points of the Picard
functors is surjective and is continuous for the geometric topologies of
every pair of presentations. Its kernel is presented, through
`KernelPresentation`, by the $K$-points of a commutative group scheme $Q$
over $K$ that is affine and locally of finite type. The homomorphism
$t=e\circ p$ onto $\mathbb Z^n$ involves no presentation of the source.
It is continuous for the geometric topology of every presentation $P$ of
the source. Since $\mathbb Z^n$ is a free $\mathbb Z$-module,
`Module.projective_lifting_property` gives a homomorphism $s$ with
$t\circ s=\mathrm{id}$. The lift is $s$, and for every presentation its
left inverse is $t$, both composed with the universe lift.

## The fibres of the surjection

It remains to show, for the geometric topology of each presentation $P$,
that $t(x)=t(y)$ exactly when some common positive power puts $x$ and $y$
in the same connected component. The private lemma `component_iff` proves
this for a commutative group $E$ with separately continuous
multiplication, a continuous homomorphism $t$ to $\mathbb Z^n$, and a
continuous map into $E$ from a space with finitely many connected
components whose image contains the kernel of $t$.

Here $E$ is the group of Picard points with the geometric topology of
$P$, and multiplication is separately continuous by `picardTranslations`.
Give the $K$-points of $Q$ the topology induced by the Zariski topology.
As $Q$ is affine and locally of finite type over $K$, it is Noetherian.
Its space of points is then Noetherian, so it has finitely many connected
components by `finite_connectedComponents_of_noetherian`. The constant
presentation `ofScheme` of the point functor of $Q$ has $Q$ at every
stage, and its stage $0$ carries this topology; its points map
continuously to the geometric topology of the presentation. The
inclusion of the kernel is a natural transformation into the affine
Grassmannian of $J$, so `geometricContinuity` makes the composite map
from the points of $Q$ to $E$ continuous. Its image is exactly the
kernel of $p$, which is the kernel of $t$.

In `component_iff`, suppose $t(x)=t(y)$. Lift all powers of $y/x$ to the
source of the continuous map. Two distinct powers have lifts in the
same connected component, hence so do the powers themselves. As
multiplication is separately continuous, projection to the component
group is a homomorphism. Hence the component of $y/x$ has finite order,
and some common positive power puts $x$ and $y$ in the same component.
Conversely, $t$ is constant on connected sets because $\mathbb Z^n$ is
discrete, so $t(x)^m=t(y)^m$ for such a power $m$. Torsion-freeness of
$\mathbb Z^n$ then gives $t(x)=t(y)$.

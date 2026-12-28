# Real reciprocity on the two Weil subgroups

`realReciprocity_abelianization` proves `IsWeilReciprocity` for
`MW.realWeilProjection` and `realReciprocity`. Thus for every finite
intermediate field \(E\) the map \(W_E\to E^\times\) is continuous and
surjective, with kernel the closure of the commutator subgroup. The topology
on \(E\) is its module topology over \(\mathbb R\).

The identification `realClosureEquiv` gives the algebraic closure degree
two over \(\mathbb R\). By primality of the degree, `realSubextension_dichotomy`
reduces the proof to the following cases.

* For the full closure, `realTopWeilEquiv` is the topological group
  isomorphism \(W_E\simeq\mathbb C^\times\) given by the complex coordinate.
  The condition of fixing the closure forces the parity to be zero. The inverse
  sends \(z\) to `ofComplex z`. Reciprocity transports this coordinate to
  \(E^\times\) by the field isomorphism. The underlying linear map is
  continuous because \(\mathbb C\) carries the real module topology.
  Bijectivity gives a trivial kernel and a trivial commutator subgroup.
  The latter is closed by the Hausdorff property transported from complex units.
* For the base field, `realBottomWeilEquiv` forgets the vacuous
  fixing condition and identifies \(W_E\) with the whole real Weil group.
  Reciprocity transports the continuous surjective signed norm
  \(zj^b\mapsto(-1)^b z\bar z\) along the base field identification.
  Its kernel is closed and contains all commutators. Conversely,
  `RealWeil.exists_commutator_j` expresses each kernel element as a single
  commutator with \(j\). Pulling the two factors back through the equivalence
  gives `realBottomReciprocity_kernel`.

These identifications derive from the explicit maps in
`Langlands.Endoscopy.TorusLLC.Reciprocity`, following J. Tate,
*Number theoretic background*, §1.4.3, printed p. 6, and the real Weil group
calculation in `Langlands.Weil.RealAbelianizationProof`.

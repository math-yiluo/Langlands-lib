# Ordinary orbital classes with an added semisimple factor

The product construction for orbital classes in J. Arthur, *A stable
trace formula I. General expansions*, §2, pp. 30–32, motivates this
extension to semisimple factors of central height. It supplies the
pairing used to analyze regular stable sums. All place sets are finite,
\(V\subseteq S\), and \(V\) contains all infinite places in the
product theorems. Write \(W=S\setminus V\).

For an added point \(y\), `CentralAtAllLifts` asks that on each global
component inducing its local tuple the height of \(y\) lie in the
image of the central height space. `semisimpleFactors` consists of
the full ordinary orbits of such points with semisimple coordinates.
The condition is on a representative and there is no boundedness
requirement. `CentralAtAllLifts.join` chooses a global component
lifting the entire tuple. The original and added heights belong to
the same central height subgroup, so their product also belongs to it.

For the product of semisimple classes, the original representative
has a character trivial on its central stabilizer for height-domain
conjugators. Height correction extends this to all conjugators.
The added-place stabilizer hypothesis in `UnramifiedProduct` handles
the second factor. Splitting the character proves the stabilizer
condition at \(S\).

`orbital_product` takes simultaneous original representatives for
the ordinary class and its semisimple part. Adjoin the same added
point to both. The Jordan decomposition uses unipotent factor one
at the added places. Both tuples have the required height, and
`orbit_product` identifies their orbits with the two products of
sets. This constructs the semisimple class witnessing membership
in the enlarged orbital index.

`CoefficientCase.Enlargement.pairSemisimple` uses the resulting sets
as an embedding. Joint restriction is surjective and both factors
are nonempty, which recovers both inputs from the product set.
`mem_pairSemisimple` records the membership equivalence. Coverage
of regular classes and normalization of integrals are separate issues.

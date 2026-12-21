# The empty unramified product

In *A stable trace formula III. Proof of the main theorems*, §9,
pp. 130–131, Arthur takes $V=S$ in the unipotent expansions (2.1)–(2.3)
of §2. This module constructs the factor over $S\setminus V$ in that
case. The product of a basis element with a bounded class and the orbital
factor $r^G(k)$ are those of *A stable trace formula I. General expansions*,
§2, p. 31, with $M=G$. The transfer to $r^G(\ell)$ uses the normalization
of §8, (8.1), p. 105.

All declarations below are in `GlobalCentralTorus.UnramifiedProduct`.
For a given distribution basis `D` at $S$, the construction uses the
same basis on both sides.

* `emptyPoint` is the unique point of $G_{S\setminus S}$. Both the
  component index and the group point are functions on an empty type.
  The torus has one point too, so the local product character is trivial.
* `emptyClass` is the orbit of this point. The singleton is compact and
  contains every power. Every bounded class is nonempty and hence contains
  the unique point. Thus `emptyClass_unique` identifies every bounded
  class with this orbit.
* `empty D` takes all complex functions on this singleton as tests.
  The orbital integral evaluates a function at the unique point,
  corresponding to total mass one. Tensoring with a test $g$ multiplies
  the original test by this value. The product with the unique class
  sends an invariant basis vector to itself with coefficient one. Its
  evaluation law follows by linearity. For orbital vectors the class
  map is the identity, since restriction from $S$ to $S$ fixes a point.
* `emptyIndexed D` takes the same singleton for the extended endoscopic
  index set, with its unique element stable. The transfer row has just
  the coefficient one. The extended basis vector is unchanged under the
  product. Injectivity of both maps on pairs follows from uniqueness of
  the second index.

The unit `emptyUnit D` is the constant one function. Both orbital factors
on it are one by definition. These constructions specify the empty factor
independently of the support conditions selecting the classes that occur
in any particular sum.

On the index sets `D.Γell`, `C.ΓEell`, and `C.ΔEell`, respectively,
`aEllS_emptyUnit`, `aEndEllS_emptyUnit`, and `bEllS_emptyUnit` identify
the coefficients of `UnramifiedEllipticCoefficients` with `C.aEll`,
`C.aEndEll`, and `C.bEll h`. In each case the given elliptic index is a
witness that the set of contributing classes contains the empty class.
For the invariant coefficient this uses membership of the index in the
support of its singleton coordinate vector. Since there is only one class,
the sum evaluates at this class, leaving the original coefficient times one.

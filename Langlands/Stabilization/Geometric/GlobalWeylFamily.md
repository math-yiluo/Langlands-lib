# A common family of Levi and extension orbits

The comparison of (9.14) in Arthur, *On the transfer of distributions.
Weighted orbital integrals*, proof of Lemma 9.2, pp. 91–94, uses an
extension orbit over each Weyl class of Levi data. This module joins the
two quotient constructions for the regrouping in *A stable trace formula
I*, §10, Lemma 10.2, pp. 133–134 and pp. 139–140.

## Classifying a flag

Fix the embedded Levi mark $m$. Write $d_i,d_j$ for selected extension
marks and $x,y$ for automorphisms of the respective data. Suppose $t$ in
the ambient dual group sends $d_i$ to $d_j$ and $xm$ to $ym$.
Then $y^{-1}tx$ fixes $m$. It takes $d_i$ to $d_j$ because $x$ and
$y^{-1}$ fix their respective marks, by `fixed_by_aut`. Thus the
extension marks belong to the same class by `classify_eq`. This is
`ArithmeticRow.Inclusion.same_class`.

`Original.Comparison` uses a relative quotient at each original Weyl
class. Its `Relative.Row` contains an arithmetic model for the Levi at
the base coordinate, an enumeration of extensions by the indices of the
unramified system, and the Weyl data of `GlobalPairOrbits`. The extension
classes are finite as a quotient of a set in bijection with this finite
enumeration. The class need not have an extension.

For each extension class we take `LeviMarks` in one common space of
positions. We assume two geometric consequences of equality of positions.
The original Levi data are Weyl translates, and over one original
representative the marked pairs are simultaneously conjugate as above.
The first condition identifies the original classes. After this
identification, `same_class` identifies the extension classes. This
proves `distinguish`.

## The two enumerations

`Comparison.family` takes the quotient of the original list as its base
and the global extension quotient in each fibre. The label type is a
singleton because this enumeration concerns only positions. In
`Comparison.actions` we use the transports of `OriginalWeylOrbits` and
the flag actions of `GlobalFlagCosets`. On the product side the image
is exactly the embedded original list, and the marked coordinates give
the position used to define the arithmetic model. On the flag side,
`flag_at` retains the specified extension class, and `flag_mem` gives
as image exactly the union of the given Levi index sets. There is no
claim that this union exhausts the whole space of flag positions.

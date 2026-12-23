# A common measure for the split orbital integrals

`splitShearOrbit` sends an adèle $x$ and a standard compact element $k$
to the left diagonal coset of $U(x)k$ in the group of determinant norm
one. For a common system of diagonal measures, `splitOrbital_eq_map`
identifies the orbital measure with a positive constant times the image
of an additive Haar measure on the adèles times Haar measure on the
compact group. `splitOrbital_integral` gives the corresponding formula
and integrability statement for every integrable complex function on
the quotient. The same constant works for all these functions.

The general lemma `exists_eq_smul_leftFibre` starts with a compact
factorization $G=BK$ and a homeomorphism $(z,x)\mapsto z a(x)$ from
$Z\times X$ to $B$ that carries a product measure to left Haar measure.
The compact factorization theorem gives the proportionality constant for
Haar measure on $G$. To compute a quotient integral, multiply the pullback
of a nonnegative function by a normalizing function for $Z$. Tonelli's
theorem allows integration first in $z$. The quotient function is constant
there and the normalizing function integrates to one on each fibre.

Apply this with the chart and Haar identity of `KPJointSplitChart` and
the norm-one Borel and compact subgroup of `KPRankTwoJordanIdeleOrbit`.
Commutativity makes the given right invariant centralizer measure left
invariant. Closedness of the diagonal follows by taking the centralizer
of the regular diagonal with entries $1,-1$.

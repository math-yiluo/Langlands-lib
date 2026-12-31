# Character bounds for a global Higgs gauge

Let $P$ be a Higgs object on the family $F$, with acting group $A$ and
commutative centralizer $H$ pulled back from the parameter. Assume the
original acting group is affine and locally of finite type, the original
centralizer is affine, and the stabilizer evaluation is regular on the
specified open in the Higgs representation. Fix a point $x$ of $F$ over a
field $L$ where $H_x$ is a torus and the Higgs field in every frame at $x$
lies in that open. Suppose a morphism $g$ from the entire frame torsor to
$A$ over $F$ has value in each frame at $x$ given by evaluating the same
$j\in H_x(L)$.

`frameRealization_pow` realizes all the $j^n$ by the maps $g^n$. For each
frame, `frameEvaluation_closed` supplies the closed immersion of $H_x$
into $A_x$. Evaluation respects powers, so the projection of this immersion
at $j^n$ agrees with the value of $g^n$ there.

For `exists_gauge_exponent`, further assume the acting group is smooth,
$F$ has a universally closed map to the spectrum of an algebraic extension
of a finite field $k$, and $L$ is algebraically closed of transcendence
degree at most one over $k$. Then $j^m=1$ for some natural number $m$
invertible in $k$.

Indeed, split the torus over $L$. The equivalence `torusCoordinates`
expresses its points as a finite family of units. Each coordinate is
evaluation of a regular function, by naturality of the split torus point
equivalence applied to the splitting itself (`coordinate_regular`). The
frame torsor is smooth by descent and surjective. Applying
`BoundedPowers.of_frames` to each of those functions and the realization
above bounds the powers of its value at $j$ with a common denominator at
each valuation. The finite family separates points, so the curve field
lemma `CurvePowerBounds.exists_exponent` gives the asserted exponent.

This argument derives a torsion criterion for use in rigidity of marked
Higgs objects.

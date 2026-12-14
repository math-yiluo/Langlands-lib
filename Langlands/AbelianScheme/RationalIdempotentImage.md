# The image of a rational idempotent on an abelian variety

For an abelian variety $A$ over a field and $e\in\operatorname{End}^0(A)$,
`RationalIdempotentImage e` records a closed immersion $j:B\to A$ of abelian
varieties and a rational homomorphism $q:A\to B$ satisfying $jq=e$ and
$qj=1_B$. In particular the inclusion can be used to pull back ample bundles.

`nonempty` constructs these data whenever $e^2=e$. Clear a nonzero integer
denominator $a$ and factor $ae$ through its schematic image with surjective
projection $p$ and closed immersion $j$. Set $q=p/a$. The quasi-section of $p$
and quasi-retraction of $j$ give a rational right inverse to $q$ and left inverse
to $j$. Applying these to $jqjq=jq$ gives $qj=1_B$.

For an action $\rho:R\to\operatorname{End}^0(A)$ commuting with $e$,
`restrictAction` sends $r$ to $q\rho(r)j$. Since $ej=j$, commutation gives
$e\rho(r)j=\rho(r)j$. This identity implies multiplicativity and equivariance
of the inclusion. These constructions derive from the schematic image and
quasi-inverse results in `RationalEndomorphismSemisimple` and its imports.

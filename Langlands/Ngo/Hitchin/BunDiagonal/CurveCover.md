# Charts on a proper smooth curve

`Coord X U` denotes functions on an open of a scheme over a field, viewed as an algebra over that field. `restr` is restriction. On a reduced scheme a function is zero exactly when its nonvanishing open is empty. Thus the function ring of a nonempty irreducible open is a domain, and restriction to any nonempty subopen is injective.

For a proper smooth scheme of relative dimension one over a field, `charts_nonempty` gives a finite cover by nonempty irreducible affine opens. Smoothness gives regularity and hence normality and reducedness. Local Noetherianity and the domain property of stalks give irreducible open neighborhoods. Shrinking to affine neighborhoods preserves irreducibility, and quasi-compactness gives the finite subcover. Different components are allowed, as is the empty scheme.

The bounds on functions used here come from two finiteness results. The Library theorem on global functions of a proper scheme gives finite dimension over the field (`finite_global`). On each chart the coordinate ring is a finite type domain of Krull dimension at most one, by the dimension bound on the whole nonempty curve. The quotient by a nonzero element has dimension at most zero and hence is finite over the field (`finite_principal`).

# Named nonarchimedean reciprocity maps

Let $F$ be a characteristic-zero nonarchimedean local field. For each finite
subextension $E$ of the given algebraic closure, `geometricReciprocity F E`
maps the Weil subgroup $W_E$ to $E^\times$. It is the component of the
unique family given by `nonarchReciprocity`. Its value on $w$ has geometric
Artin symbol equal to the image of $w$ in $\operatorname{Gal}(L/E)$ for
every finite abelian $L/E$ in the closure. The corresponding normalization
sends a uniformizer to geometric Frobenius on unramified extensions.

`arithmeticReciprocity F E` sends $w$ to the inverse of this value.
`oppositeConvention` and involutivity give `isArithmeticReciprocity_iff`
from `isGeometricReciprocity_iff`, so the arithmetic symbols characterize
this family uniquely as well. In both conventions the map is continuous
and surjective and its kernel is the closure of the commutator subgroup.
These facts follow from `nonarchReciprocity` and `IsWeilReciprocity.inv`.

For a p-adic field with its canonical topology and valuation,
`geometricReciprocity_padic` identifies the chosen family with
`padicReciprocity` by the geometric characterization. Inverting this
equality gives `arithmeticReciprocity_padic`.

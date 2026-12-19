# The hyperspecial facet and the ordinary-class sum

`LieSumData.FacetComparison` isolates the ordinary-class input used for
the unit in Waldspurger, *Changement de caractéristique et intégrales
orbitales pondérées*, §7.3, p. 1812 and §§8.2–8.5, pp. 1813–1815.
The input consists of an equivalence of the two finite sets of ordinary
classes, equality of the facet terms under that equivalence, and positive
centralizer ratios shared by the paired classes. The ratios may vary
with the class. Establishing these data for particular groups requires
a separate comparison.

For a special fibre with $n$ rational points and dimension $d$ over the
field of size $q$, put $a=nq^{-d/2}$. The inflated constant function of
§8.5 is $a^{-1}$ times the lattice indicator. If the ambient and
centralizer Haar measures change by $a$ and $h$ respectively, the left
quotient measure changes by $a/h$. See `HyperspecialUnitStatement` for
the comparison by compact subgroup masses and Waldspurger, *Endoscopie
et changement de caractéristique*, Lemma 3.1.1, p. 29 and §3.3, p. 31.
`facetTerm` uses precisely this scaled quotient measure, with fixed
height vectors and real measure.

`facetTerm_eq` pulls both constants out of the integral and cancels
$a$. The square root of the absolute Lie discriminant stays outside
the integral in both conventions, as in §5.2, p. 1785 and
Halleck-Dubé, §16, pp. 149–150. No discriminant occurs in the class
character. Multiplication by $h^{-1}$ is injective for positive $h$,
which gives `FacetComparison.unitTerm_eq`. Reindexing the sum and
using equality of the characters gives `FacetComparison.value_eq`.
Taking the trivial character gives `FacetComparison.trivial_eq`.

`unitTerm_eq_zero` checks the orbit function on quotient representatives.
If no conjugate lies in the lattice, that function is identically zero.
`value_eq_zero` applies this observation to every summand.

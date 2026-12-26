# Exactness at the direct sum of local cocharacter groups

`CocharacterExactStatement` formulates the exactness of the bottom row
in Kaletha, *Global rigid inner forms*, §3.7, Corollary 3.7.4, p. 47, in
the absolute orbit model. It asks for the linear assertion for any
additive commutative coefficient group with a stable inner subgroup and
an action through a finite Galois quotient. The source treats the
cocharacter groups of a torus and its quotient by a finite subgroup.
The formulation here extends the linear assertion beyond these lattices.

Fix a number field, a family of place embeddings and one index splitting
the coefficient action. Write $M$ for the larger coefficient group and
$L$ for its inner subgroup. For a chosen place above $v$ write $I_vL$
for augmentation by its decomposition group, and $IL$ for augmentation
by the full absolute Galois group. A family

$$
x\in\bigoplus_v (M/I_vL)_{\mathrm{tor}}
$$

has zero sum after projection to $(M/IL)_{\mathrm{tor}}$ if and only if
it is the family of normalized orbit sums of a single torsion class of
degree-zero divisors with coefficients in $L$ away from the chosen
positions, modulo `CocharacterData.relations`. The splitting index
places no support restriction on $x$. The family already has finite
support by the direct sum convention.

For admissible lifts and a splitting tower, `Tower.Admissible.limitEquiv`
and `Tower.Admissible.cocharacterLocalization_of` describe the global
group and its maps in terms of finite representatives as in §3.7.
`PlaceSystem.sumMap_localizations` supplies the implication from a
global lift to vanishing. This statement concerns only exactness at the
middle linear term. The vertical comparisons with rigid cohomology in
the corollary require additional results.

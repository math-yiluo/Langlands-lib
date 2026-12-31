# Positive depth under a cyclic fixed-point embedding

`Langlands.Geometry.Building.cyclicWeilDescent` proves
`CyclicWeilDescentStatement`. The argument uses the fixed-point results
`finiteGroupBuilding` and `fixedPointMoyPrasad` for $H=\operatorname{Res}_{L/K}(G_L)$.
It adapts the split torus and root calculations of `MoyPrasadDescentReduction`
to an abstract finite Galois $K$-algebra that is a field. Cyclicity and the
prime-to-residue-characteristic degree are hypotheses. Galois theory gives
$|\operatorname{Gal}(L/K)|=[L:K]$, and the residue field extension preserves
the characteristic, so the degree is also coprime to the characteristic of
the residue field of the valuation ring of $K$.

## The embedding and its base apartment

A central split torus in $G$ stays central under $c$. Under the Weil point
bijection its points act through their scalar extensions, which are central
in $G_L$. The commutator criterion over the infinite field $K$ promotes this
calculation on rational points to centrality of the morphism. The group $H$
is connected reductive by separability of $L/K$. Apply `finiteGroupBuilding`
with the identity inclusion into the represented fixed-point group. Its
apartment clause at $1$ supplies $h$, a homomorphism $f_0$ from the chosen
split torus of $G$ to that of $H$, and an affine map $a$, with
$I(x)=h\cdot a(x)$ in the base charts. The homomorphism realizes $c$ on the
split torus after conjugation by $h$.

The conjugated maximal split torus in $H$ is stable by
`exists_splitTorusIso_of_fixedPoints`, since the image of the smaller split
torus is fixed. This gives maps $u_t$ for the action on the split torus.
Factoring the smaller torus through its torus centralizer and evaluating over
$L$ gives `exists_weilEvaluation_torusFactor`. Now `weilRoots_image_restrict`
and `weilRoots_fiber_transitive` show that restriction along $f_0$ maps the
roots onto the smaller root system and that each fibre is a single orbit.
Transport by the inner isomorphism relates the roots of the conjugated torus
to those in the original chart.

## Positive depths and translates

`weilTorusFiltration_comap_eq` compares the torus terms by preimage under $c$,
using the coprime degree. Both groups are evaluated over $K$, so the depth
is $r$ on both sides. For $r>0$ the constant function with value
$\operatorname{ord}(r)$ is concave since $r\leq r+r$. The torus comparison
and the root calculation therefore allow `fixedPointMoyPrasad` to be applied.
`depthMoyPrasad_ord` identifies the two groups with the minimal congruent
Moy–Prasad groups. This gives stability and the desired preimage on the
base chart.

For $g\in G(K)$, use $c(g)h$ and the same $a$. Equivariance gives the chart
formula. The element $c(g)$ is fixed by every automorphism in the action, so
conjugation by it commutes with the action. The preimage identity follows
from $c(g^{-1}xg)=c(g)^{-1}c(x)c(g)$. These two calculations are packaged
in the private lemma `translate`.

The source for the argument is Kaletha and Prasad, *Bruhat–Tits Theory: A New
Approach* (2023), Theorem 12.7.1(1) (pp. 458–459), Proposition 12.8.5
(pp. 462–463), and §12.9.1 through Proposition 12.9.4 (pp. 463–465), read
with the authors’ corrections of 1 November 2024 (pp. 48, 50). The proof
only compares groups over $K$ and uses the group conclusion of fixed-point
descent. It does not identify the filtration with one normalized over $L$.

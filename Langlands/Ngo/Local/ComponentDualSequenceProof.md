# Duals of the geometric component sequence

`Langlands.Ngo.Local.componentDualSequence` proves
[`ComponentDualSequenceStatement`](ComponentDualSequence.md). It combines
the boundary description of Ngô, *Le lemme fondamental pour les algèbres
de Lie*, Proposition 3.9.7 (p. 53), with the two duals of Proposition 3.9.2
(pp. 50–53). The geometric sequence for $v=f\circ l$, the cameral class
and centre formulas, and the hypotheses on the central sections are inputs.

## The boundary in coinvariants

Unpack `HasPicardComponentSequence` and give the Picard groups of the
relative identity component $J$ and the original group $G$ their geometric
topologies from the two supplied presentations. Write $p:P(J)\to P(G)$
for the quotient on points, $g$ for its map on components and $c$ for
projection to $\pi_0P(J)$. The boundary on components is $c\circ\delta$,
where $\delta$ includes the special fibre components into $P(J)$.
For $M=Y_I$ the cocharacter coinvariants, the given identification
$e:\pi_0P(J)\simeq M$ satisfies
$$
 e(c(\delta(\mathrm{red}(x))))= f(l(\mathrm{sectionLoop}(x)))
$$
for every integral section $x$.

Apply [`cameralBoundary`](CameralBoundaryProof.md) to this equation.
The specified constant sections meet every reduction component, and
their loop comparisons are constant Weil points. The cameral centre
formula identifies the class of an integral central character with that
of the constant lift of its reduction. Thus the first conclusion of
`cameralBoundary` identifies $e(\operatorname{im}(c\circ\delta))$ with
the classes under $f$ of restrictions of all integral central characters.

## Torsion and the two duals

The map $p$ is continuous because it is a quotient map. Use the preceding
image equality, surjectivity of $g$ and exactness at $\pi_0P(J)$ in
[`picardComponentDual`](PicardComponentDualProof.md). It gives an
identification $j$ of characters of $(X_I)_{\rm tors}$ over $K$ with
$M_{\rm tors}$, compatible with the cameral class map. The map
`centreToCoinvariants` first sends centre components to those characters,
then applies $j$ and includes $M_{\rm tors}$ in $M$. The result is
$$
 e(\ker g)=\operatorname{im}(\mathrm{centreToCoinvariants})
          =\ker(\mathrm{coinvariantMap}).
$$

`RealizesPicardDual` therefore uses $M$ and the image of `coinvariantMap`
as the two character groups. Their diagonalizable duals represent inertia
invariants in the dual torus and the kernel of restriction to centre
components, respectively. The character descent criteria use the inertia
image in the Weyl group. The proof appends these conclusions to the
original witnesses, preserving $p$, $e$ and the connected model quotient.

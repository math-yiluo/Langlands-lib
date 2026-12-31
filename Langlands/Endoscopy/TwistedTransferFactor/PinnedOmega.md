# The twisting character on the connected twisted centralizer in pinned coordinates

`PinnedOmegaStatement` gives the restriction in KS Lemma 4.4.C for a [matching diagram](GeometricTerms.md) with [Weyl actions](WeylComparison.md) and a [rational maximal torus transported by the diagram conjugator](DiagramTransport.md). The parameter in the character test is given directly in the pinned dual torus. The chart action is a conclusion and the construction uses no separate centre chart as an input.

Work over a nonarchimedean local field of characteristic zero. The source is connected reductive. Assume [root generation and a closed torus embedding](PinnedCentre.md) in the dual model, and fix a [toral correspondence](../TransferFactor/ToralRelativeStatements.md). The ambient action on cocharacters must be the one transported from the rational maximal torus. The [diagram action](DiagramFixed.md) then holds.

For a geometric projection $\pi$ and a matrix parameter $z$, the character test on $\chi:G(F)\to\mathbf C^\times$ asks for a central cochain $b$ with
$$j_G(\pi^*b(w))=z(w)$$
for every Weil element $w$, such that $b$ [corresponds](Omega.md) to $\chi$ in the chosen normalization. For each of the two normalizations there is a unique such $\chi$ for the given parameter $a$, and the test is equivalent to the one with the cocycle $a'$ from the datum. On $I(F)$, where $I$ is the identity component of the twisted centralizer represented in the diagram, this character is trivial. The statement makes no assertion about other components.

## Sources

- `kottwitz-shelstad-1999-foundations-twisted-endoscopy`, SHA-256 `1363bde68b000fe9dbd8677e6da5cc65cf28449abb4f026b34dbde8c3068d6f3`, §4.4 pp. 44–46, comparison of the actions, equation (4.4.2) and Lemma 4.4.C. Here the torus and matrix hypotheses give the action comparison and the central embedding used in the restriction.
- `kottwitz-shelstad-1201-5658-v1-pdf`, SHA-256 `eaa0a8ab1e182e0297dd9b4e46c296fa370060a5f0c2d90136b4d925700a0904`, §§5.3–5.4 p. 14 for the two normalizations, related on this character by inversion.

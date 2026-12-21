# Elliptic coordinates of compatible families

Arthur, *The endoscopic classification of representations*, §3.4, pp. 150–151, introduces (3.4.11) and gives the following common-source description. Write a family as $(g_e)_{e\in\widetilde{\mathcal E}_{\rm ell}(N)}$ with $g_e\in\widetilde{\mathcal H}(G_e)$. It has finite support in $e$, and for one $f\in\widetilde{\mathcal H}(N)$ it satisfies
$$
  (g_e)^{G_e}=f^{G_e}\qquad\text{for every } e.
$$
The two sides are respectively the stable image and the twisted transfer. This is the description used here. Arthur relates it to finite sums of decomposable compatible families by Proposition 2.1.1 (§2.1, p. 57). The equivalence with such a decomposition is not a conclusion of this module. In particular the common source may be a joint smooth archimedean test.

In Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, §4.3, pp. 94–95, (4.3.13) and the discussion preceding Proposition 4.3.4, transfer is indexed by $(G,\xi)$. The stable images on nonelliptic data are determined by the elliptic coordinates. We retain only the elliptic coordinates. Different embeddings on one group can have different indices, hence different matching conditions. No equality of functions on nonelliptic groups is being asserted.

## Coordinates and measures

`FamilySystem D L a` uses the source adelic Hecke space `D.space` and an index type `E` with elliptic `EndoscopicDatum L a` at each index. Each target has an affine group scheme, its adelic Hecke datum and its local symmetries as in [Hecke](Hecke.md). `Test e` imposes these symmetries at each place, as on Arthur pp. 56, 146. The index in an application must enumerate the intended data with their embeddings. The structure alone does not assert completeness or irredundancy of the list.

The two linear maps are in common coordinates on strongly regular orbital values. `stable e` acts on all target tests, `imageAt e` on symmetric tests by restriction. `transfer e` includes the transfer factors and the orbital measures in the same normalization, so `Matches` compares values directly without multiplying by a global endoscopic coefficient. The reduction is unchanged under any simultaneous injective linear change of row coordinates. It constructs neither map and asserts no normalization comparison. Application to a given transfer requires those particular maps.

`compatible` is a submodule of the dependent product. `Fam` contains the functions themselves with a proof of compatibility, so two choices of source give the same family if the target functions agree. Different target functions with the same stable image remain distinct. `member e` evaluates at one coordinate.

## Projection criterion

`FamilyProjectionStatement` isolates a deduction used in passing from transfer to the test variation in Arthur, Corollary 3.5.3 (p. 163), and Mok, Proposition 4.3.9 (pp. 99–100). It assumes that each transferred image has some symmetric representative (`HasTransfers`) and each source has nonzero transferred image at only finitely many indices (`FiniteImages`). Then each source matches some family. Moreover
$$
 \operatorname{member}_e\text{ is onto}\quad\Longleftrightarrow\quad
 \operatorname{im}(\operatorname{imageAt}_e)\subseteq
 \operatorname{im}(\operatorname{transfer}_e).
$$
This reverse inclusion is `Lifts e`. The same equivalence holds for `SpectralSide.Embeds` under bijections identifying families and the selected test space and commuting with evaluation. It applies separately at any member, including a companion member. There is no simultaneous prescription of two members. The local simple-datum surjectivity in Arthur, Corollary 2.1.2 (p. 61), motivates `Lifts`. Its global version, finite support and individual transfers require separate arguments. The criterion uses no character identities or packet results.

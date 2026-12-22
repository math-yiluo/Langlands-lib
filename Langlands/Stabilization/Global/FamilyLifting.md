# Lifting the stable image of a symmetric test

`FamilyLiftingStatement` isolates the passage from local surjectivity to the reverse inclusion `FamilySystem.Lifts e` used in `FamilyProjectionStatement`. For one coordinate $e$ it concludes
$$
\operatorname{im}(\texttt{imageAt}\ e)\subseteq\operatorname{im}(\texttt{transfer}\ e).
$$
Thus every symmetric adelic test at $e$ has the same stable orbital evaluations as the transfer of some source test. This statement alone does not give simultaneous transfer on all other coordinates.

Arthur, *The Endoscopic Classification of Representations*, §2.1, Corollary 2.1.2, pp. 61–62, gives local surjectivity onto the outer-invariant stable quotient for a simple datum. The global common-source criterion appears after (3.4.11) in §3.4, pp. 150–151, and the use of surjectivity in Corollary 3.5.3 is on p. 163. For unitary groups see Mok, *Endoscopic Classification of Representations of Quasi-Split Unitary Groups*, arXiv:1206.0882v5, §3.1, Proposition 3.1.1(b), (3.1.9), p. 44, and §4.3, pp. 95, 99–100. Each choice of embedding specifies its own coordinate. The conclusion is conditional on the local image hypotheses, with no assertion of surjectivity for an arbitrary composite datum.

## Product and measure conventions

The two systems of `ProductLevels` supply the subgroup families, compatibility, covering of compact sets and separation conditions of `RestrictedHecke` and `HeckeAssembly`. The source symmetry $\tau$ may consist of identities. A symmetric source test nonzero at the identity is required. The statement takes the one-place, level, decomposition and assembly results as explicit premises.

`ProductRows` uses the given symmetric slice spaces on the source and target, with **one joint infinite factor**. Each `OrbitalPair` evaluates a test at all regular indices $j$ of the global coordinate, using the corresponding local rows. Its `Lifts` condition requires a single source factor matching the given target factor on every row. This is assumed at each finite place and separately for the joint infinite space. The latter hypothesis must be verified on joint tests even for several infinite places.

For every sufficiently large set $S$ of finite places, `Factors` requires two formulas, one for the transfer and one for the stable evaluation, each of the form
$$
 w(j)\,O_\infty(u;j)\prod_{p\in S}O_p(v_p;j)\prod_{p\notin S}O_p(\mathbf 1_p;j).
$$
They apply whenever the function in the corresponding adelic space is the specified `restricted` product. The outside function is `outsideValue`, including the inverse central character. The unit rows include all local measure and transfer normalizations. The common $w(j)$ allows the same remaining global measure conversion on both sides. The outside product is required to converge as the net over finite subsets (`HasProd`). The equality of source and stable unit rows outside a fixed exceptional set is a separate fundamental lemma hypothesis. The two formulas and this equality have to be established for the given orbital maps. No spectral endoscopic character identity is used in the statement.

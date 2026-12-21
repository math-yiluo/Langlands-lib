# Realization of a chosen highly non-tempered summand

`starSelect` proves [StarSelectStatement](StarSelect.md). It formalizes the choice made just after Lemma 6.4.2 in Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations and co-tempered A-packets of classical groups*, arXiv:2410.13504v3, §6.4, pp. 109–110. The choice supplies the marked summand and its standard module for the setting of Corollary 6.5.2. The scalar equation of that corollary is outside this result.

## Choosing the occurrence

Fix the inducing occurrence $d$ of $\pi_0$ and its standard module $I(\mathfrak m_0)\rtimes\tau_0$ from `StarSource`. Choose a splitting from `R.Realizes p N`. Apply the assumed `HighlyNonTemperedExistenceStatement` with this splitting, the single GL block, `ExistenceInputs` and the given standard module. Only the existence part of the lemma is needed. It yields a summand $s$ over $d$, a tempered representation $\tau$ as in Definition 6.4.1, a standard module $I(\mathfrak m)\rtimes\tau$ for the summand, and split maps $f,g$ with $g f=1$.

The hypothesis `StarSource.tempered` realizes $\tau$ as the label of an occurrence $c$ in a tempered packet $z$. The equality of group and representation allows substitution of this label in the standard module. For $y=(d,s)$, `N.preserves` identifies the summand's label with the label at `N.matchOcc y`. Thus the head of the standard module is the required ambient representation, while the inducing occurrence remains $d$.

## Realizing the two inductions

Let $E$ be the equivalence `R.blockInd` from the packet induction to the binary induction. `selectedMaps` uses $E f$ and $g E^{-1}$ as inclusion and retraction. Cancellation gives $(g E^{-1})(E f)=1$, hence also injectivity of the inclusion. Smoothness of the binary external tensor product and of the finite tensor product of segment representations tensored with $\tau$ gives the two induction models in `StarData`.

The standard induction uses the enumeration supplied by the head witness, with **non-increasing** segment midpoints. This makes the equivalence in `HNTRealization` the identity. For the last field of `StarInductionModels`, any other admissible description of the same multisegment gives a new enumeration equality by transitivity. The segments, their order and the parabolic model are unchanged, so the same identity equivalence works.

## Marking the data and the operator

For a good GL block, `selectedDim` uses the insertion formula to compute the dimension of the selected generator as $(h a)b$ from its two dimensions. In the other case `starGenerator` selects no generator. The inducing and tempered packet coordinates supply `StarKeyData`. The given ordinary parameter decomposition supplies `StarOrdinary`, retaining the downstairs tempered occurrence, Weil representations and segment assignments. Together with the two models and the realization of $N$, these give `StarMarked` at $y$.

Finally take $P$ to be the self-map of `R.blockOp` for `p.flipAll` at the support class of $d$. For any `StarMaps` with paired map equal to $P$, this equality gives the last field of `StarAt`. Its remaining fields follow from the choices of $d$, `N.matchOcc y` and the smooth binary induction.

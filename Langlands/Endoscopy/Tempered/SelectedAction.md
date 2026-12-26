# Restriction of the ordinary paired action

`Langlands.Endoscopy.Tempered.selectedAction` proves
`Langlands.Endoscopy.Tempered.SelectedActionStatement`, the comparison of
the ordinary paired action on the full inductions with the selected
connected inductions (AGIKMS, Appendix D.2). The proof constructs, for each
selected index, an inclusion into a restricted full induction that
intertwines the two self-maps, together with an equivariant left inverse,
and only then passes to Whittaker functionals. No character independence on
the identity component is needed.

The private predicate `selectedPiece A T` records the data of the first
conclusion: $H$-intertwiners $\iota : Y \to I|_H$ and $\pi : I|_H \to Y$
with $\pi\iota = 1$ and $A\iota = \iota T$.

## When the parabolic meets both components or the group is connected

In the covering case, the first clause of the `OrbitFibre` condition says
that the distinguished class lies in the selected set, so it gives a fixed
class whose tag maps to the selected index. By the surjectivity field
`Branches.onto` of the Levi branching data, choose a residual occurrence $b$
and a summand $k$ with this fixed label. In `coverPiece`, the inclusion and
projection of that summand are inflated and twisted by the half modulus
(`Chart.inclusion`, `Chart.projection`). Apply smooth induction to both maps
and use the open subgroup induction equivalence coming from $G = PH$
(`includeSection`, `openSubgroupInductionEquiv`). The left inverse identity
is pointwise the corresponding identity on the chosen Levi summand.

To compare the normalized operators, evaluate a section at $h \in H$. Pair
the ambient integral with a smooth functional and the connected integral
with the pullback of its restriction by the inclusion. The lift and the
integration subgroup lie in $H$, so the inclusion formula for the section
identifies the integrands there. `Formula.compare` identifies the values,
and `separate` applies smooth dual separation using compact open
cofinality. Then `Branches.fixed` identifies the returning action on the
inclusion itself. Injectivity of the open subgroup induction equivalence
gives the identity on full sections.

## When the parabolic is contained in the identity component

The bijection in the selection gives the residual occurrence. `insidePiece`
uses the inclusion by zero extension from `twoPieceInduction`. Restriction
of sections (`openSubgroupInductionRestrict`) is its equivariant left
inverse. For the intertwining identity, `Inside.onSections` gives the
connected formula on $H$ and vanishing off $H$. The latter is preserved by
the linear returning equivalence.

## Transport along the pairing

`changePair` transports a retract across an equivalence conjugating the
endomorphisms. For a conjugate pair the intermediate representation is
$Y \circ c$. Write $\rho$ for the full induction and choose the given
$\varepsilon$ satisfying $h\varepsilon = \varepsilon c(h)$. Replace the
inclusion $i$ and projection $p$ by $\rho(\varepsilon^{-1}) i$ and
$p \rho(\varepsilon)$ respectively. `untwistPair` uses the displayed
identity with $c^{-1}(h)$ to prove that both new maps are equivariant for
$Y$. They still compose to the identity, and the full self-map commutes
with translation by $\varepsilon^{-1}$. This step does not require $c$ to
preserve a chosen Whittaker datum.

## Whittaker invariance and generic summands

In `onPiece`, pull a connected Whittaker functional back by the projection.
The given identification of the two Whittaker data makes this a full
Whittaker functional. Evaluate its invariance on an included vector and
cancel the projection against the inclusion. This proves the first part of
the second conclusion.

`fixesGenericOfFixed` then gives the identity on every generic summand of
any indicated splitting. Let $S_i$ be a generic summand of $Y$ with
inclusion $\mathrm{inc}_i$, and put $E = T\,\mathrm{inc}_i - \mathrm{inc}_i$.
Write $E(y)$ as the sum of its components $\mathrm{proj}_j E(y)$ along the
splitting. Each map $\mathrm{proj}_j E : S_i \to S_j$ is an intertwiner
between irreducible representations, so it is bijective or zero. If it were
bijective, its inverse composed with $\mathrm{proj}_j$ would be a left
inverse of $E$. Pulling a nonzero Whittaker functional $\ell$ of $S_i$ back
along this left inverse gives a Whittaker functional $L$ of $Y$ with
$L(E z) = \ell(z)$. But $L$ is fixed by $T$, so $L \circ E = 0$ and
$\ell = 0$, a contradiction. Hence every component vanishes, $E = 0$, and
$T$ is the identity on $S_i$.

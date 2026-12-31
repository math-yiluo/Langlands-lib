# One descent for ordered matching and the signed source

`Langlands.Endoscopy.Tempered.orderedSignedSource` proves
[`OrderedSignedSourceStatement`](OrderedSignedSourceStatement.md). For the
place `P`, write $y$ for the residual key and $s_0$ for the residual component
of the chosen word. The proof constructs a parabolic `C` and a signed source
`D` together. The twist family `D.Y` descends from `C.T` and works for every
signed Weyl element $w$ and residual component $s$. Only the matching witness
stored in `D.matching` specializes to the chosen word.

The motivation comes from Atobe, Gan, Ichino, Kaletha, Mínguez and Shin,
*Local intertwining relations and co-tempered A-packets of classical groups*,
arXiv:2410.13504v3. Section 1.10, pp. 29–30, normalizes the extension on the
Levi by a twisted endoscopic identity. Lemma 6.3.1, pp. 106–107, compares it
with the Whittaker normalization for a single GL block and the action of a
residual component. Appendix D.2, pp. 181–182, uses the action on a generic
constituent. The construction here supplies common inducing data for these
calculations in the tempered setting. The orbital formulas, including their
paired trace normalization, remain hypotheses.

## Constructing the ordered parabolic

By `Presents` at the ambient key, every block has Arthur dimension one.
The multiset equation `P.p.blocks` includes every residual block among them.
Applying `Presents` at $y$ gives residual temperedness. The positive number of
GL blocks makes the presentation proper, so `ProperInduction.smaller` allows
the lower hypotheses at $y$, giving in particular pairing and multiplicity
freeness.

The reflection argument needs a class in the residual support. At split
$O(0)$ the endpoint hypothesis supplies an occurrence. Elsewhere
`OrderedSigned.occurrence` uses `Generic.SmoothStrong` in `ResidualSelection`
to choose a generic member of the selection. Its tag occurs in a summand of
some full packet occurrence by the coverage hypothesis. In either case
`toSupport` gives the required class.

With this class, the signed lift equations and the GL coordinates,
[`blockSources`](BlockSources.md) gives normalized sources $T$, one for each
appearing label. At every position `ProperInduction.gl_smaller` permits the
coordinate calculation `TemperedGLCoordinates.line`, giving involutivity of
the group twist. For **every** descent $U$ of $T$, `Descends` identifies the
group twists with the prescribed ones and `blockSources` shows that the
operators fix the prescribed Whittaker functionals. These are the two
premises of the orbital hypothesis. This proves `C.orbit`, completing `C`
with the given unpaired realizations, Levi factors, ordered cuts and geometry.

## Using a single family

For each smaller tempered key of the residual index, keep ECR2. When
`OrderedSwap.Outer` holds, the first part of
[`componentOrderedFibers`](../CoTempered/ComponentOrderedFibersProof.md)
combines pairing, multiplicity freeness, pairing bijectivity and the
determinant action to give the connected fibers. Thus
[`orderedTemperedMatching`](OrderedTemperedMatching.md) applies to `C`.
It gives `Generic.ProductECR` for each $s$ and a single descent $U$ together
with signed lifts and matches for all $(w,s)$. Set `D.Y` to this $U$ and use
the match at `P.z.toWeyl` and $s_0$ for `D.matching`. The original family of
matches still proves the universal conclusion.

Set $\varepsilon$ to `OrderedSwap.shift I y` evaluated at $s_0$. At split
$O(0)$ the shift is one, so `TrivialEndpoint` gives the endpoint branch of
`D.residual`. Elsewhere use the residual component from ordered matching and
the supplied selection. If $\varepsilon\ne 1$, `OrderedSigned.outside` reads
the two tests in the shift definition. The key is even orthogonal away from
the endpoint and $s_0$ lies outside the plus subgroup. Its degree is positive
because the only even orthogonal index of degree zero is split $O(0)$.
Pairing bijectivity now supplies injectivity, and the exterior detection
hypothesis applies at this same shift.

Finally, keep $(N_0,\xi)$ and take the GL subgroup and character to be

$$
A=\prod_j N_{b_j},\qquad \eta(a)=\prod_j\chi_{b_j}(a_j),
\qquad b_j=\texttt{P.p.gl}\ j.
$$

Membership in $A$ gives each projection condition. For $n\in N_{b_j}$,
`OrderedSigned.axis` inserts $n$ at $j$ with identity entries elsewhere.
[`DirectProduct.whittakerCharacter_apply`](CharacterProductProof.md) and
`Fintype.prod_eq_single` reduce the character value to $\chi_{b_j}(n)$.
Both subgroup and character pairs, the shift and the Levi factors therefore
agree with the specified data by construction.

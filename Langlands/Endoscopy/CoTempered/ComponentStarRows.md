# One-block scalar tests with component-tempered tails

`ComponentStarFieldTestsStatement` is a conditional implication for a realized
count on a presentation with one GL block. It states the existence of a tested
summand over every inducing occurrence and, given ambient multiplicity one,
the distinguished action in **every** splitting. The module contains no proof.

## Mathematical inputs

The source is AGIKMS, *Local intertwining relations and co-tempered A-packets
of classical groups*, arXiv:2410.13504v3. See Hypothesis 6.1.1 on p. 103,
Lemmas 6.2.1 and 6.3.2 on pp. 104 and 107–108 for the reductions,
Definition 6.4.1 and Lemma 6.4.2 on pp. 109–110 for the summand, Lemma 6.4.3
on pp. 113–114 for its image and the top action, Theorem 6.5.1 on pp. 114–118
for the comparison, Corollary 6.5.2 on pp. 118–119 for (⋆), and the start of
§7 on p. 119 for its use. The component convention and the split examples
are detailed in `ComponentHNT`. This formulation isolates consequences of
the source hypotheses. In particular, Corollary 6.5.2 gives an equivalence
under its hypotheses. **Validity of (⋆) is a separate input** here, the
calculation undertaken in §7. Neither packet axioms alone nor the existence
of a standard module is asserted to supply it.

## Dictionary for the component branch

Fix a local system `L`, field `F`, table `B`, operators `R`, presentation
`p` at `x`, and realized count `N`. In the co-tempered application the
Deligne length is one. The Arthur length $b$ is the actual positive
`B.C.arthurDim (p.gl j)`.

* In `StarOneDiagram.standard` the field predicate `StarCommonField.Rows`
  quantifies over all inducing occurrences at one block index `j`.
  `ComponentOneDiagram` has the same quantifiers. For each occurrence `d`
  choose `X` in `ComponentStandardRow F p j d` in place of `StarStandardRow`.
  Keep the marked Weil constituents, family, tempered **parameter** at `X.y`,
  packet occurrence `X.c`, degree identity and odd `StarCentralModel`.
  Test the actual **representation** $\tau_0$ at `X.c` by
  `IsComponentStandardModule` for the label at `d`. Use
  `ComponentExistenceInputs` at `d`, `X.m`, $\tau_0$, `X.ρ`, $1,b$ in
  place of the global `ExistenceInputs`. The four conditions and changes in
  quantification are given in `ComponentHNT`.
* `ComponentInducing X` specifies the coordinates otherwise constructed
  for `StarSource`. It supplies `StarInducing` with the same block index,
  `F.Fixes` (place, Deligne length, character and measure), the field models
  of the block, its Deligne part and Weil label, and the tempered ordinary
  parameter at `X.y`. `ordinary` realizes $\phi_{\pi_0}$ by adding the paired
  pieces for `X.m` to that parameter with `F.E.segment`. This is the
  decomposition used in `StarSourceField`. `I.adim` and `index` identify
  `I.F.b` with $b$. All comparisons at this occurrence use this one choice.
* Instead of a `StarSource.tempered` comparison for full-centre tempered
  tails followed by `StarSelection`, require the comparison **for each
  summand satisfying `IsComponentHNT`**. For this `s`, `ComponentSelection`
  provides a realizing packet occurrence `c` at `z`, the `StarTempered`
  coordinates, including the generator in odd length, and the actual
  `ComponentHNTTempered` assertion for that label. Its first conjunct
  replaces `StarData.tempered`. Its other conjuncts retain the even equality
  or the odd central embedding. `positive`, `L`, `sorted` and `head` give
  the selected standard module of `N.label _ s` with precisely these data.
  `incl` with a left inverse embeds that irreducible into the binary
  induction on the support of `d`. The comparison asks for a realization
  for this summand, without prescribing a particular inclusion or requiring
  a comparison for every way of writing its standard module.
* `StarOneDiagram.marked` uses `PacketSeries.AtKey`. Here the image, top
  action and specialized commutation needed from that calculation are
  supplied directly in `ComponentStarTest`. The gamma equation is also
  supplied there. This replaces the use of `StarOneDiagram.deletion` and
  the recursive packet steps to reach (⋆). The component branch makes no
  claim to derive these comparisons from their restricted counterparts.
  In particular it never asks for an element of `StarData`, `StarMarked`,
  or `StarPacketCase` at the exceptional occurrence.

Write $A$ for the sign `B.sign` at `N.matchOcc ⟨d,s⟩` on the component of
`p.flipAll`, and $E$ for the value of the pairing at `c` on `T.gen`,
with trivial component for `none`. In `ComponentStarTest` the normalized
gamma quotient is exactly `Q.I.F.ratio`, using the Arthur parameter of the
inducing packet in the numerator and the ordinary parameter above in the
denominator. The equation asks for its extension at zero with value $A$
for even $b$, $A/E$ for odd $b$. The column consists of an injection $i$
from the selected standard module into a top induction, a top operator $T$
and a vertical map $v$ to the binary induction. Require

$$
\mathrm{im}(vi)=\mathrm{im}(\mathrm{incl}),\qquad
Ti=\begin{cases}i & b\text{ even},\\ E i & b\text{ odd},\end{cases}
\qquad P v=c\, v T .
$$

Here $P$ is literally the self-map of `R.blockOp` at the same occurrence,
index and flip, and $c$ is a nonzero extension value of the same quotient.
This expands the direction of `MainDiagram.Commutes` on that induction.
The column records just the properties used afterwards. It does not
specify the analytic construction of the maps or fix all the intermediate
parabolics. These are explicit comparison hypotheses, with no presupposed
`OnSummand` or `Distinguished` conclusion.

## Reading the implication

`ComponentStarFieldTestsStatement` takes `ComponentHNTExistenceStatement`
and `OneBlockStatement` as inputs. The intended deduction selects `s` by
Lemma 6.4.2 using a splitting from `Realizes`. The conditional comparison
at this `s` then gives `HasComponentStarTests L F N`. Uniqueness of the
extension value and the nonvanishing of a character value make the action
of $P$ on the indicated image equal to $A$ in both parities. The binary
comparison transports it to the presentation induction. Ambient
multiplicity one identifies the image with the corresponding copy in any
splitting, as in the passage from `StarAt` to `OnSummand` in `StarSummand`.
This argument explains why the inputs suffice without a hypothesis of
full-centre integrability on the selected tail.

`StarDiagramCoverage L F N models` allows either the original `models`
and `StarOneDiagram L F N` together, or `ComponentOneDiagram L F N`.
It is a sufficient condition, with no test on the ambient group alone.
The choice covers all `d` for this count and may change between counts.
Use the second option even on an ordinary starting group if a required
deletion or recursive row cannot be provided in the original language.
`CoveredStarTestsAt L F x` likewise accepts `HasStarTests` or
`HasComponentStarTests` separately at each realized one-block count.
This preserves the old normalization wherever the original comparisons are
available. A change to the hypotheses alone would leave the same obstruction
in `HasStarTests`, which existentially requires `StarData`.

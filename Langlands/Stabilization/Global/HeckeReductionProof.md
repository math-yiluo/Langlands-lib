# Proof of the preliminary comparison on a simple group

`heckeReduction` proves [HeckeReductionStatement](HeckeReduction.md). This covers the first two identities in the proof of Arthur, *The endoscopic classification of representations*, Proposition 3.4.1, pp. 149–150, (3.4.8)–(3.4.9), and their unitary counterparts in Mok, *Endoscopic classification of representations of quasi-split unitary groups*, arXiv:1206.0882v5, Proposition 4.3.4, pp. 95–96, (4.3.19)–(4.3.21). The proof assumes the eleven hypotheses of the statement. It uses the level, descent, sum, induction, discrete and split statements directly. The blocks statement is only passed on to the induction statement. The term statement is only passed on to the sum statement. The fixed-radius, joint and ordinary statements are only passed on to the split statement. Everything else is bookkeeping.

Throughout, $q$ is the class map `G.T.transfer.val` from the classes of the simple stage `G.X` to those of the ambient stage `G.Z`, and `O : G.ProperSystem R t` is fixed. Write $I$, $L$, $U$, $W$ for `O.I`, `O.L`, `O.U`, `O.W`, and $V$ for the finite set of places `G.X.V`.

## Two auxiliary lemmas

- `HeckeSpectrum.ExpandsAt.sub`: if `ExpandsAt V I P` and `ExpandsAt V L Q`, then `ExpandsAt V (I - L) (P - Q)`. Each field is checked separately.
  - `good` is taken from the first expansion.
  - `total` follows from `Finsupp.sum_sub_index`.
  - For `bound`, take the union of the two finite sets of labels, using `Finsupp.support_sub`.
  - For `eigen`, the two expansions give level tests $g_1, g_2$, both with underlying function the convolution of the given test. So they are equal (`Subtype.ext`), and the two eigenvalue relations subtract.
- `HeckeStage.component_eq_mapDomain`: `X.component q A c f` is the coefficient at $c$ of `Finsupp.mapDomain q (A f)`. This holds by definition.

## The class identity

The first conclusion is `O.B.ClassIdentity q (G.invariant t - G.stable t) O.C'`.

1. `HeckeSumStatement` applies to the system `O.B`. Its inputs are:
   - admissibility, `O.admissible`;
   - the existence of convolved tests at every admissible level, taken from the `eigen` field of `O.trace`;
   - the form $I-L$ with the total identity `O.total`;
   - the stable expansions `O.expansions` of the proper data.

   It gives level parts $P$ and class parts $C$ with `ExpandsAt G.X.V (I - L) P` and `Expands G.X.V (I - L) P C`, and `O.B.ClassIdentity q C O.C'` for every class map, in particular for $q$.
2. By `ExpandsAt.sub`, $U-W$ is also a level expansion of $I-L$, built from `O.trace` and the level part of `O.stable`. The uniqueness conjunct of `HeckeDescentStatement` (with `G.X.levels`) gives $P_S=(U-W)_S$ for every $S\supseteq V$.
3. Let $f$ be a test at a level $S\supseteq V$. The `group` field of `Expands` for $C$ gives $C(f)=$ `Finsupp.mapDomain classOf` $(P_S f)$. The previous step rewrites this as `Finsupp.mapDomain classOf` $(U_S f - W_S f)$. By `Finsupp.mapDomain_sub` and the `group` fields of `O.classes` and of the global part of `O.stable`, this equals `G.invariant t f - G.stable t f`.
4. `ClassIdentity` only evaluates class parts on tests at levels $S\supseteq V$. So the class identity for $C$ is the class identity for `G.invariant t - G.stable t`.

## Proper products outside the image

Now assume `R.Below N` and `G.P.Separates`, and fix $c$ with `¬ G.P.Occurs t c`. `HeckeInductionStatement`, applied to the blocks statement, `G.P`, `R` and these two hypotheses, gives two facts at $(t,c)$:

- `¬ G.P.ProductSource R t c`;
- for every `HeckeLevi` datum, joint level and class map, the `Sources` condition implies `EmptyProper` on the joint fibre.

Let $e$ be a proper datum and $g$ a symmetric test on `O.B.Y e`. Suppose the component at $c$ along `q ∘ (O.B.M e).T.transfer.val` of `O.C' e` were nonzero at $g$. Then the `product` field of `O` would give `G.P.ProductSource R t c`, a contradiction. So these components vanish, which is the first part of the second conclusion.

## The two terms on symmetric tests

Every test $f$ of `G.X` lies at some admissible level. The test space supplies a Hecke bound for $f$, and the second conjunct of `HeckeLevelsStatement` (with `G.X.levels`) gives a level $S\supseteq V$ containing every test with that bound. So $f$ is the inclusion of a test $f_S$ at level $S$.

Now let $f$ be symmetric. For each $e$, the `symmetric` field of `O` gives a symmetric test $g_e$ matching $f$, so the family $(g_e)$ satisfies `O.B.Matching S f_S`. Evaluate the class identity of the previous section at $f_S$, $(g_e)$ and the class $c$:

- On the left, `Finsupp.mapDomain_sub` and `component_eq_mapDomain` give the invariant component at $f$ minus the stable component at $f$.
- On the right, `Finsupp.finsetSum_apply` and `Finsupp.smul_apply` give $\sum_{e}\iota_e$ times the coefficient at $c$ of `(O.B.M e).classTerm q (O.C' e (g e))`. By the definition of `classTerm` and by `component_eq_mapDomain`, this coefficient is the component treated in the previous section, so it is zero.

Hence the invariant and stable components at $c$ agree on symmetric tests. This is the second part of the second conclusion, and also the `stable` field of `G.Reduced t c`.

## Empty proper selections

Fix `T : G.SpectralSystem R t O`. The instance `T.regular` is installed locally (with `let`), so that the regular-class instances in the type of `T.spectral` are the ones the split statement uses. For each admissible level $S$, the `proper` field of `T` gives the `Sources` condition of `T.H` on `G.D.level S h`, for the map $q$ at $(t,c)$. The induction statement therefore gives `EmptyProper` on the whole joint fibre. This is the first part of the last conclusion.

## The discrete trace and the level sums

`G.D.IsTrace q t c` requires two things for every test $f$:

- trace class of the compressed operator, which is `T.traceClass c f`;
- equality of the invariant component at $c$ with its trace.

For the equality, put $f$ at a level $S$ as above. `HeckeSplitStatement` applies at $S$ with the joint level `G.D.level S h`, with `T.spectral S h`, `O.trace` and `O.classes`. Its second conjunct applies because the height space `T.V` is a subsingleton (`T.trivial`), `T.ordinary` holds, the joint level is `G.D.level S h` by definition, `T.partition.cover t c` holds, and so does `T.traceClass c`. It gives a linear form $M$ with `G.D.IsTrace q t c M` and the comparison of `HeckeLevi.Comparison` with main term $M$. At $f_S$ that comparison gives two facts:

- the invariant component at $c$ equals $M(f)$ plus the proper remainder;
- the remainder vanishes under `EmptyProper`.

`EmptyProper` was shown in the previous section, so the component equals $M(f)$, which is the trace of the compressed operator by `IsTrace` for $M$. Since every test lies at some level, the invariant component satisfies `IsTrace` on all tests.

Finally, `HeckeDiscreteStatement` applies with `T.partition.cover t c` and `T.traceClass c`. Its equivalence between `IsTrace` and `AtLevels` turns the trace identity into `G.D.AtLevels q t c` for the invariant component. This completes `G.Reduced t c` and the proof.

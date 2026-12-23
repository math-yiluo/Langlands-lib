# Connected even orthogonal rational realization and comparison

For a finite extension $K$ of $\mathbb Q_p$, $m$ hyperbolic pairs and $d\in K^\times$, `EvenOrthogonal.MatrixModel.rationalParabolics K m d` realizes the rational parabolics of `points m d`. The binary summand is $\langle 1,-d\rangle$. This covers both connected even orthogonal forms of AGIKMS Appendix C.1, including residue characteristic two. The general linear blocks are over $K$.

`parabolic_iff K m d P` characterizes the rational parabolics as the conjugates of `standardParabolic K s` for all standard flags $s$. For a specified flag, `flag_maximal_iff` tests its conjugate stabilizer by `MaximalFlag s`. `maximal_iff K m d P` gives the resulting classification for arbitrary subgroups.

| Form | Flags giving maximal proper parabolics |
| --- | --- |
| Nonsplit | One common space of dimension $1$ through $m$ |
| Split with $m>0$ | One common space of dimension $1$ through $m-1$, or either single completion of dimension $m+1$ |
| Split with $m=0$ | None |

The first row also gives no proper parabolics at $m=0$. In the split case a cut at $m$ requires both terminal stabilizers. Once this cut is excluded, the selected nodes recover the entire flag. Equality of common indices recovers each positive cut, and the two terminal membership tests recover the optional completion. Thus singleton sets of nodes recover exactly the flags in the table. In the nonsplit case this argument uses ordinary cut indices and the impossibility of a completion.

`flagSystem` packages the realization and these two flag criteria. It uses `Binary` for nonsquares, `SplitPlane` for a split plane and `Split` in higher split dimension. In the split case a root is chosen internally to fix the chart. Both completions remain available. `normalizedComparison K m d` applies the connected comparison of `ClassicalNormalizedComparison`, giving rational series coverage and the normalized Jacquet, induction and occurrence comparisons at maximal proper parabolics. All these statements concern the special orthogonal matrix group.

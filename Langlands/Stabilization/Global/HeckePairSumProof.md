# Proof of the fixed-radius sum of selected twisted terms

`heckePairSum` proves [HeckePairSumStatement](HeckePairSum.md). The statement is the invariant side of Arthur, *The endoscopic classification of representations*, §3.2, (3.2.3), at one radius $t$, with the spectral decomposition of Mœglin and Waldspurger, *Stabilisation de la formule des traces tordue*, vol. 2, X.5.1–3, by infinitesimal character $\nu$ and outside spherical character $c^V$. The implemented proof is a formal deduction from two of the hypotheses of the statement, `FixedRadiusStatement` and `HeckeRegroupStatement` (the latter applied to the two remaining hypotheses `AdelicUnitSumStatement` and `AdelicLevelSumStatement`), from the fields of `HeckeLevi.PairTrace` and `HeckeLevi.AtRadius`, and from the definition of `HeckeRegroup.piece`. It does not follow a printed argument.

Fix the data of the statement: the pair dictionary $J$ at the finite set $V$, the semi-finite family $d$ on the spectrum $S$, the level test $f$ and the test $\varphi$ with `PairTrace` $P$, the radius $t$ and the linear form $L$ with `AtRadius` $A$. Write $\lambda$ for `heckeLabel J.twist.smooth V J.K`, so that `J.label a` is $\lambda(a)$ and `J.labels` is the image $\lambda(J.\mathrm{pairs})$.

## The fixed-radius expansion over pairs

Apply `FixedRadiusStatement` to the away level `J.K` with its comparison `J.level`, the pair set `J.pairs`, the datum `H.B`, the proper terms `H.terms V` and the integrability `H.test (includeLevel f)` of the test. It gives two things.

- The labelling $\lambda$ is injective.
- Under `LabelTraceBound` on `J.labels`, for the radius map `J.norms.imaginarySize` and the radius $t$, the height-zero coefficients `coefficient (λ a) … 0`, indexed by the pairs $a$ with imaginary size $t$, have sum `atRadius … J.labels J.norms.imaginarySize t`.

The bound `LabelTraceBound` holds by `labelTraceBound_of_components` applied to the main and proper bounds `A.mainBound f` and `A.properBound f`. By `A.trace f` the value of `atRadius` is $L(f)$, where $f$ is included in the test space by `includeLevel`. The index type of the second item is the subtype of pairs `{a // a ∈ J.pairs ∧ J.norms.imaginarySize a.1 = t}`. It is equivalent to the subtype `{a : J.pairs // J.radius a = t}` of the statement, by an equivalence that does not change the underlying pair, and the coefficient at a pair is `H.joint J f a` by definition. So (`Equiv.hasSum_iff`)
$$\sum_{a\in J.\mathrm{pairs},\ \mathrm{radius}(a)=t} \texttt{H.joint J f}\,a = L(f).$$

## Passing to infinitesimal and outside characters

Let $e$ send a pair $a$ of radius $t$ to the pair $(\nu_a, c_a)$ in `Shell J.norms t × K.Character V`, where $\nu_a$ is the infinitesimal character of $a$, which lies on the shell because the radius of $a$ is its imaginary size, and $c_a$ is `P.character a`.

- $e$ is injective. If $e(a)=e(b)$, then $a$ and $b$ have the same infinitesimal character and the same outside character. By `P.label` both $\lambda(a)$ and $\lambda(b)$ equal `heckeLabel J.twist.smooth V (K.away V)` of that common pair, so $\lambda(a)=\lambda(b)$, and $a=b$ by the injectivity of $\lambda$.
- Let $g(\nu,c)$ be `S.trace (S.part d V ν c) φ`. If $(\nu,c)$ is not of the form $e(a)$, then $g(\nu,c)=0$ by `P.outside`. Indeed, a pair $a$ with infinitesimal character $\nu$ and `P.character a = c` has radius the imaginary size of $\nu$, which is $t$, and then $e(a)=(\nu,c)$.
- $g(e(a))$ is `H.joint J f a` by `P.joint`.

By `Function.Injective.hasSum_iff`, $g$ has sum $L(f)$ over `Shell J.norms t × K.Character V`.

## The iterated sum

Apply `HeckeRegroupStatement`, with `AdelicUnitSumStatement` and `AdelicLevelSumStatement`, to $S$, the norms `J.norms`, the semi-finite family $d$ and the test $\varphi$, at the radius $t$. The set $V$ contains the ramified places (`P.good`) and $\varphi$ is the unit off $V$ (`P.unit`). So for every $\nu$ on the shell, the terms $g(\nu,c)$ over $c$ have sum `S.traceAt d ν φ`, and the inner sums $\nu\mapsto\sum_c g(\nu,c)$ have sum `piece S J.norms d t φ`.

The fibre sums and the sum of $g$ over the product give, by `HasSum.prod_fiberwise`, that $\nu\mapsto$ `S.traceAt d ν φ` has sum $L(f)$ over the shell. By definition `piece S J.norms d t φ` is the `tsum` of these traces over the shell, so $L(f)$ equals it (`HasSum.tsum_eq`). This is the third assertion. Rewriting $L(f)$ as the piece in the sum over pairs of radius $t$ gives the first assertion. Rewriting the piece as $L(f)$ in the iterated sum given by `HeckeRegroupStatement` gives the second.

Of `HeckeRegroupStatement` only the inner and iterated sums at the radius $t$ are used. Of `FixedRadiusStatement`, the summability of the norms of the coefficients is not used. Of `AtRadius`, the fields `omega`, `eigen` and `finite` are not used, and of `PairTrace` the fields `test` and `level` are not used.

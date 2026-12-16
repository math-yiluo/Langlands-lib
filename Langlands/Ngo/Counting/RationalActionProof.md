# Counting twisted points by compactly supported traces

`rationalActionCount` proves `RationalActionCountStatement` for an action
$A$ of a finite constant group $P$ on a separated scheme $X$ of finite type
over a finite field $k$. It uses the twisted point and weight conventions of
Ngô, *Le lemme fondamental pour les algèbres de Lie*, §§8.1.2–4, pp. 136–137
(`ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`).
Here $P$ can be noncommutative. The result gives an average of individual
Weil traces. Identifying this average with a trace on a character subspace,
as in the commutative setting of Proposition 8.1.6 on p. 138, is a separate
comparison.

## A single twist

Write $\sigma$ for geometric Frobenius on the geometric points of $X$.
For $p\in P$ the fibre `FixedTwist p (frobenius A)` is

$$
F_p=\{x\mid A(p)\sigma(x)=x\}=\{x\mid A(p)^{-1}x=\sigma(x)\}.
$$

Thus `fixedTwistEquiv A p` identifies $F_p$ with the degree-one
`frobeniusFixedPoints` of $e=A(p)^{-1}$. Each $F_p$ is finite by
`finite_frobeniusFixedPoints` with iteration index $0+1$.

`inverse_pow` proves by induction that the $n$-fold composite of $e$ is
$A((p^{-1})^n)$. The successor step writes the new factor on the left
of the group product because it acts last. Taking $n=|P|>0$ gives the
identity by `pow_card_eq_one`. This supplies the finite-order hypothesis
of `weilPointCount` in `WeilConjectures.TraceFormula.Statement`.

Applied in degree one, that theorem equates the alternating stalk trace
of compactly supported cohomology of the Weil unit for $e$ with the
fixed-point count cast into the endomorphism ring of the unit at the
geometric base point. The inverse ring equivalence from
`bijective_pointUnitEndRingHom` preserves natural number casts by
`map_natCast`. Transporting the count along `fixedTwistEquiv` then gives
`twistTrace_eq_card`, namely $\mathrm{twistTrace}(A,\ell,p)=|F_p|$ in
`PadicAlgCl ℓ`.

## The weighted sum

The map $(x,p)\mapsto(p,x)$ identifies the twisted objects with the finite
disjoint union $\coprod_{p\in P} F_p$. The action clause of
`Langlands.GroupoidCardinality.basic` now gives finiteness of the action
groupoid and converts its weighted cardinality into a sum over these
objects divided by $|P|$. This constructs the finiteness witness before
choosing $\ell$ or the character $\chi$.

An arrow labelled $h$ changes $p$ to $hph^{-1}$, so `twistWeight` is
invariant and has value $\chi(p)$ throughout the fibre. `Fintype.sum_equiv`
and `Fintype.sum_sigma` reindex the sum and split it into its constant
fibre sums. Consequently

$$
\sum_{[(x,p)]}\frac{\chi(p)}{|\operatorname{Aut}(x,p)|}
=\frac{1}{|P|}\sum_{p\in P}\chi(p)|F_p|
=\frac{1}{|P|}\sum_{p\in P}\chi(p)\,\mathrm{twistTrace}(A,\ell,p).
$$

The inversion in the point equation changes the automorphism used in the
trace and leaves the weight $\chi(p)$ unchanged.

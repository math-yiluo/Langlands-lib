# Generic occurrences and the trace of an intertwiner

`Langlands.Endoscopy.Tempered.genericCoefficient` proves
[`GenericCoefficientStatement`](GenericCoefficientStatement.md). The proof
keeps an index $a=(b,i)$ for each occurrence of an irreducible $\pi_a$ in
the given splitting of $R_b$. Write $e_a$ and $p_a$ for its inclusion and
projection. The operator $T_b$ in the application includes the pairing
scalar from §D.2 of AGIKMS.

## Finding the generic occurrence

Write $W(V)$ for the space of $(U,\chi)$-equivariant linear functionals
on $V$. Choose a nonzero $\ell$ on the given line $W(R_{b_0})$. Since
$\sum_{a=(b_0,i)} e_a p_a=1$, some restriction $\ell e_{a_0}$ is nonzero.
This makes $a_0$ generic.

For any generic $a=(b,i)$, choose a nonzero $m\in W(\pi_a)$. The pullback
$m p_a$ belongs to $W(R_b)$ and is nonzero because $p_a e_a=1$. The
vanishing hypothesis forces $b=b_0$. Now $m p_a$ spans $W(R_{b_0})$.
If $a\ne a_0$, orthogonality gives $p_a e_{a_0}=0$, forcing
$\ell e_{a_0}=0$. This contradiction proves uniqueness.

## Trace expansion

`admissibleSchur_scalarEndomorphism` applied to $p_a T_b e_a$ gives a
scalar $c_a$ with $p_a T_b e_a=c_a\,\mathrm{id}$. The hypothesis
`FixesGeneric` gives $T_{b_0} e_{a_0}=e_{a_0}$. Evaluating the diagonal
identity on a nonzero vector then gives $c_{a_0}=1$.

For a Schwartz–Bruhat test $f$, admissibility gives a finite-rank operator
$F_b=R_b(f) T_b$. The intertwiner $T_b$ commutes with $R_b(f)$, so this
order gives the same operator as in §D.2. Expand $F_b=\sum_{a=(b,i)}e_a p_a F_b$.
Since $p_a F_b$ has finite rank, `FiniteRankEnd.trace_comp_of_hasNoetherianRange`
gives $\operatorname{tr}(e_a p_a F_b)=\operatorname{tr}(p_a F_b e_a)$.
By `Hecke.integratedAction_intertwiner` for $p_a$,

$$p_a F_b e_a=\pi_a(f) p_a T_b e_a=c_a\pi_a(f).$$

Taking traces and summing over $b$ yields

$$\operatorname{operatorSum}(f)=\sum_a c_a\Theta_{\pi_a}(f),\qquad
\sum_{a\text{ generic}} c_a=c_{a_0}=1.$$

The second equality uses uniqueness. The first allows $T_b$ to mix
equivalent copies. For each isomorphism class in $R_b$, adding the
diagonal entries gives the multiplicity-space trace of §D.4.

## Constructing a detecting test

`testForOccurrences` takes the quotient of the finite occurrence set by
representation equivalence. Representatives of distinct classes are
pairwise inequivalent, so `BaseChange.exists_twistedDistribution_test_values`
applies with the identity automorphism and identity endomorphisms.
`BaseChange.twistedDistribution_one` identifies the resulting distributions
with ordinary characters. Prescribe value one on generic representatives
and zero on all others. `Character.distribution_eq_of_equivariant` and
`Whittaker.hasFunctional_iff_of_equiv` transport the character values and
genericity to every occurrence. Substitution in the trace expansion gives
$\operatorname{operatorSum}(f)=1$. Linearity then implies $f\ne 0$.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
`agikms-2410-13504-v3-pdf`, SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`,
§D.2, pp. 181–182 and §D.4, pp. 188–189. The argument formalizes the
character expansion and generic coefficient on p. 188 under the stated
splitting, Whittaker and normalization hypotheses. The group test is an
additional consequence of interpolation. The comparison of regular
nilpotent coefficients under transfer lies outside this theorem.

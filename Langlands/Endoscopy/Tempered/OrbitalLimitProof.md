# The regular limit by differences of shifts

`orbitalLimit` proves `OrbitalLimitStatement`. Write \(M_r\) for the regular
terms and \(L_b\) for the lower terms of the given `CharacterGerm`, and
\(\sigma\) for the shift on tests. The proof has three steps, carried out by
the private lemmas `OrbitalLimit.vanish`, `OrbitalLimit.decay` and the
theorem itself.

## Tests killed by every germ term

Let \(W\) be the subspace of tests \(f\) with \(R_n(f)=0\) for all
sufficiently large \(n\), the threshold depending on \(f\). Each \(R_n\) is
invariant, so the difference between a translate of a test and the test
itself is annihilated by every \(R_n\) and lies in \(W\). A test vanishing
on \(N\) has compact support disjoint from \(N\), so concentration puts it
in \(W\) as well. Hence every linear functional on tests that annihilates
\(W\) is an invariant distribution supported on \(N\).
`finiteOrbitDistributionSpanning`, applied to the closed finite union of
orbits and the orbital distributions supplied by `FiniteCone`, places such a
functional in the span of those orbital distributions. Each of them is a
regular or a lower term. By algebraic duality
(`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`), a test killed by
all \(M_r\) and all \(L_b\) belongs to \(W\). This is `OrbitalLimit.vanish`.

## Removing the lower terms

`OrbitalLimit.decay` shows that \(R_n(f)\to0\) when all \(M_r(f)\) vanish.
Induct on a finite set \(S\) of lower indices outside which the \(L_b(f)\)
also vanish. For every \(i\), the test \(\sigma f-c_i f\) has vanishing
regular terms, and \(L_b(\sigma f-c_i f)=(c_b-c_i)L_b(f)\).

- If \(S\) is empty, \(f\in W\) by the first step, so \(R_n(f)\) is
  eventually zero.
- If all indices in \(S\) have the same multiplier \(c=c_i\), then
  \(\sigma f-cf\) is killed by every germ term, hence lies in \(W\). Since
  \(R_{n+1}(f)=R_n(\sigma f)\), the sequence \(R_n(f)\) eventually satisfies
  \(R_{n+1}(f)=cR_n(f)\) with \(|c|<1\), and tends to zero
  (`OrbitalLimit.geometric`).
- If \(c_i\ne c_j\) for some \(i,j\in S\), then for \(b\in S\) the test
  \(\sigma f-c_b f\) has its lower terms supported in \(S\setminus\{b\}\),
  so the induction hypothesis gives \(R_n(\sigma f-c_b f)\to0\) for
  \(b=i\) and \(b=j\). The difference of these two tests is
  \((c_j-c_i)f\); dividing by \(c_j-c_i\) gives \(R_n(f)\to0\).

## The regular part

Choose for each \(r\) the isolating test \(f_r\) of the hypothesis, with
\(M_s(f_r)=\delta_{sr}\) and \(R_n(f_r)\to\Delta_r\). For a test \(f\), the
test \(f-\sum_r M_r(f)f_r\) has vanishing regular terms; its lower terms
need not vanish. By the second step, applied with \(S\) the set of all
lower indices, \(R_n\) of it tends to zero. Adding the finite sum
\(\sum_r M_r(f)R_n(f_r)\to\sum_r\Delta_r M_r(f)\) gives
\[
 R_n(f)\longrightarrow\sum_r\Delta_r M_r(f).
\]

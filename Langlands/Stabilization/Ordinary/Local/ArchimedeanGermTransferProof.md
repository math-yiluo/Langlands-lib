# Differentiating the regular matching equations

`Langlands.Stabilization.Ordinary.Local.archimedeanGermTransfer` proves
`Langlands.Stabilization.Ordinary.Local.ArchimedeanGermTransferStatement`
(module `Langlands.Stabilization.Ordinary.Local.ArchimedeanGermTransfer`).
It uses `dualMap_eval` and `RowsNear.transfer_vanishing` from
`Langlands.Endoscopy.Weighted.OrbitalGermProof` and Mathlib's iterated
Fréchet derivatives.

## Local duality

The shrinking rows and the detection hypothesis give
`RowsNear.transfer_vanishing`: \(T\) maps the vanishing space of \(A\)
at \(L\) into that of \(B\) at \(L'\). Transposition therefore sends the
target local dual \(D_B\) into the source local dual \(D_A\).

For the equivalence, if the evaluations of \(Tf\) and \(g\) agree
eventually on the selected regular locus, detection puts \(Tf-g\) in the
target vanishing space, so every \(\delta\in D_B\) annihilates it.
Conversely, if every \(\delta\in D_B\) annihilates \(Tf-g\), then
\(Tf-g\) lies in the vanishing space because a subspace equals the
common kernel of its algebraic annihilator
(`Subspace.forall_mem_dualAnnihilator_apply_eq_zero_iff`), and the
evaluations agree eventually.

## Smooth functions equal on a locally dense set

The private lemma `smooth_eq_near` takes \(U\subseteq E\) whose closure
is a neighborhood of zero and two complex functions, smooth at zero,
that agree on \(U\) near zero. Smoothness at zero, lowered to order zero,
gives continuity of both functions at every point of a neighborhood of
zero. In a smaller neighborhood every point \(x\) lies in the closure of
\(U\), so the filter of \(U\) near \(x\) is nontrivial, and the two
functions agree on \(U\) near \(x\). Uniqueness of limits along that
filter gives equality at \(x\). Hence the functions agree on a
neighborhood of zero. The set \(U\) may omit zero and whole
hyperplanes.

## Radial distributions

`radialDistribution` evaluates the iterated real Fréchet derivative of
order \(n\) at zero of \(x\mapsto b(x)(g)\) on a fixed tuple of directions
\(d\). Additivity of iterated derivatives (`iteratedFDeriv_add_apply`)
and their commutation with constant complex scalars
(`iteratedFDeriv_const_smul_apply`) make this a complex linear functional
on the target quotient. This is the distribution \(\delta\) of the
statement.

To see \(\delta\in D_B\), take \(g\) in the target vanishing space and let
\(V\) be the set of target indices where the evaluation of \(g\) is zero,
so \(V\in L'\). The generators of `orbitalPairs m V` lie in the kernel of
evaluating the second component at \(g\), hence so does their span. By
the pair hypothesis for \(V\), \(b(x)(g)=0\) for \(x\in U\) near zero.
`smooth_eq_near` gives \(b(x)(g)=0\) on a neighborhood of zero, so every
iterated derivative at zero vanishes and \(\delta(g)=0\). The first part
gives \(T^*\delta\in D_A\).

Finally `dualMap_eval` puts every generating pair into the kernel of
\((\alpha,\beta)\mapsto\alpha-T^*\beta\). Take \(V\) to be the whole target
index set. Then \(a(x)=T^*b(x)\), hence \(a(x)(f)=b(x)(Tf)\), for
\(x\in U\) near zero. `smooth_eq_near` applied for each fixed source test
\(f\) shows that the two scalar functions agree on a neighborhood of
zero, so their iterated derivatives at zero coincide:
\((T^*\delta)(f)=\delta(Tf)=D^n_0[a(\cdot)(f)](d)\).

## Scope

The proof is local duality for fixed orbital families and real
differential calculus on \(E\). It uses no weighted stabilization, no
trace formula and no induction hypothesis of the stabilization, and no
finite dimension assumption on the local test quotients.

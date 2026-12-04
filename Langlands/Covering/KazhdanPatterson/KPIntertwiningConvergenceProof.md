# Proof of convergence of the standard genuine intertwining integrals

This module proves `KPIntertwiningConvergenceStatement` (module
`Langlands.Covering.KazhdanPatterson.KPIntertwiningConvergenceStatement`)
as the theorem `kpIntertwiningConvergence`. This is the convergence
assertion in the first sentence of Kazhdan and Patterson, *Metaplectic
forms*, Publ. Math. IHÉS 59 (1984), Proposition I.2.3(b), pp. 62–64
(PDF pp. 29–31), on the Kazhdan–Patterson covers of \(\mathrm{GL}_r(F)\),
\(r>0\), with the specified torus formula.

Let \(g\) lift the permutation matrix of \(w\) and let \(\pi\) have order
one. Assume that for every root \((i,j)\) with \(i<j\) and \(w(j)<w(i)\)
the root power character `kpRootPowerCharacter` of the central
character of \(P\) has absolute value below one at \(\pi\). Then, for
every Haar measure on the lifted intertwining subgroup, the standard
integral \(\int S_f(g^{-1}a\,x)\,da\) converges absolutely for every
vector and every point. Moreover, it is the scalar value of an
intertwiner into the principal series of the Weyl pullback.

Kazhdan and Patterson reduce to rank one and compute there. The Lean
proof uses a different route:

- the rank-zero and rank-one cases of the module
  `Langlands.Covering.KazhdanPatterson.KPSimpleIntertwiner`, which
  bound the rank-one integral by a positive spherical integral instead
  of computing it;
- the length-additive composition theorem `hasKPIntertwiningIntegral_comp_succ`
  (module `Langlands.Covering.KazhdanPatterson.KPIntertwiningCompositionProof`).

## The root condition

- `kpRootDiagonal_eq_zpow`: the diagonal coroot of \((i,j)\) at \(\pi\)
  is \(\pi^{e_i-e_j}\).
- `norm_kpRootPowerCharacter`: \(|\omega_{(i,j)}^n(\pi)|\) equals
  `powerAbs` at a lift of \(\pi^{e_i-e_j}\), raised to the \(n\)-th
  power. The root power character evaluates \(\omega\) at the section
  over \(\mathrm{diag}(\pi^{e_i-e_j})^n\). This element and the \(n\)-th
  power of the lift lie over the same matrix, so they differ by an
  element over the identity, where \(|\omega|=1\)
  (`nnnorm_character_of_mem_ker`).
- `PowerRootCondition`: `powerAbs` at a lift of \(\pi^{e_i-e_j}\) is
  below one for every root inverted by \(w\).
  `powerRootCondition_of_norm` derives it from the hypothesis of the
  statement.
- `powerRootCondition_weylTwist`: let \(s=(k\,k')\) be the adjacent
  transposition with \(k'=k+1\), suppose \((ws)(k')<(ws)(k)\), and let
  \(g\) lift \(s\). If \(P\) satisfies the condition for \(ws\), then
  the Weyl pullback of \(P\) by \(g\) satisfies it for \(w\). `powerAbs`
  of the pullback at a lift of \(\pi^{e_i-e_j}\) is `powerAbs` of \(P\)
  at a lift of \(\pi^{e_{s(i)}-e_{s(j)}}\) (`powerAbs_weylTwist`,
  `permutation_inv_conj_torus`). Let \((i,j)\) be a positive root
  inverted by \(w\). It is not \((k,k')\), because \(ws\) inverts
  \((k,k')\) and so \(w\) does not. Since \(s\) is adjacent, it makes
  only \((k,k')\) negative (`lt_of_simpleReflection_lt`), so
  \((s(i),s(j))\) is positive. It is inverted by \(ws\), because
  \((ws)(s(i))=w(i)\) and \((ws)(s(j))=w(j)\).

## Induction on the length

`isKPIntertwiningHaarMeasure_kpInversionMeasure`: the coordinate measure
is a Haar measure with mass \(\mu_F(\mathcal O_F)^{\ell(w)}\) on the
integral points (by `eq_kpInversionMeasure` and
`exists_kpIntertwiningNormalizedHaarMeasure`).

`exists_hasKPIntertwiningIntegral_coordinate`: under the power root
condition, the standard integral for the coordinate measure converges
absolutely and is realized by an intertwiner. The proof is by strong
induction on \(\ell(w)\).

- For \(w=1\) this is `exists_hasKPIntertwiningIntegral_one`.
- Otherwise \(w\) has a descent \(s=(k\,k')\), \(k'=k+1\), with
  \(w(k')<w(k)\) (`exists_descent`). Write \(w=w_1s\) with
  \(\ell(w)=\ell(w_1)+1\), choose a lift \(g_2\) of \(s\) and write
  \(g=g_1g_2\).
  - The condition at \((k,k')\) gives the simple-root condition
    (`rootValue_exponentCharacter_simple`). So
    `exists_hasKPIntertwiningIntegral_simple` realizes the integral for
    \(g_2\).
  - The inherited condition and the induction hypothesis realize the
    integral of \(g_1\) for the Weyl pullback of \(P\) by \(g_2\).
  - `hasKPIntertwiningIntegral_comp_succ` composes the two realizations
    into a realization for \(g=g_1g_2\).

## Arbitrary Haar measures and the statement

`kpIntertwiningConvergenceAtCover` proves
`KPIntertwiningConvergenceAtCover` for covers of \(\mathrm{GL}_{m+1}\).
It takes the coordinate measure for the additive Haar measure
`Measure.addHaar`. Every Haar measure on the lifted intertwining
subgroup is \(c\) times it with \(0<c<\infty\)
(`exists_eq_smul_kpInversionMeasure`). The intertwiner is rescaled by
`exists_hasKPIntertwiningIntegral_smul`. `kpIntertwiningConvergence`
writes \(r=m+1\) and applies this to the cocycle of the statement.

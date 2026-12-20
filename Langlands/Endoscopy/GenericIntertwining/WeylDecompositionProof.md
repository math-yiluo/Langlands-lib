# The Weyl integral by change of variables

`Langlands.Endoscopy.GenericIntertwining.weylDecomposition` proves
[`WeylDecompositionStatement.{u, v}`](WeylDecompositionStatement.md).
Write \(a=\tilde x\) for the representative of the Weyl lift and
\(Q=a^{-1}Ea\). The two unnormalized operators satisfy
\[
  (Jf)(g)=(J'f)(a^{-1}g), \qquad J=L(a)\circ J'.
\]
The hypotheses give the integral formulas for every section and point and
require conjugation by \(a\) to carry the same-Levi quotient measure \(\nu\)
to the Weyl quotient measure \(\mu\).

## Proof

Extensionality of intertwining maps, linear maps and the section subtypes
reduces the equality to evaluation on a section \(f\) at \(g\). By `Lift.Realizes`,
the Weyl integrand descends to a function \(H\) on
\((aN_Da^{-1}\cap N_E)\backslash N_E\) with
\(H([u])=f(a^{-1}ug)\). Its weak integral against \(\mu\) is \((Jf)(g)\).

Let \(c=\texttt{h.quotient}\). Lean first proves that \(H\circ c\) has the same
weak integral against \(\nu\). For each smooth dual functional \(\ell\),
`MeasurePreserving.integrable_comp_of_integrable` gives integrability after
composition. The integrability of \(\ell\circ H\) gives almost everywhere
strong measurability for \(\mu=c_*\nu\), so `integral_map` gives
\[
  \int \ell(H(c(q)))\,d\nu(q)=\int \ell(H(p))\,d\mu(p)=\ell((Jf)(g)).
\]
This uses measurability of the forward map supplied by `MeasurePreserving`.

Left translation with scalar \(1\) evaluates \(J'f\) at \(a^{-1}g\) by
`one_smul`. To compare this value with \((Jf)(g)\), Lean applies
`HasIntegral.unique`. Smoothness of \(\pi\) and the compact open subgroups
given by `Plancherel.StandardIntertwining.compactCofinal` for the closed
Levi \(D.M\) ensure that the smooth dual separates vectors.

It remains to show that \((J'f)(a^{-1}g)\) represents the integral of
\(H\circ c\). By `LeviParabolic.Realizes` and `hasWeylIntegral_iff_of_formula`,
it suffices to check the same-Levi formula on representatives \(v\in N_Q\).
`Lift.Transports.quotient_mk` and the group laws give
\[
  H(c([v]))=H([ava^{-1}])=f(a^{-1}(ava^{-1})g)=f(v(a^{-1}g)),
\]
which is precisely the required integrand.

## Source and scope

Atobe, Gan, Ichino, Kaletha, Mínguez and Shin, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv:2410.13504v3,
§1.7, p. 24 (the Weyl integral) and §A.6, p. 151 (the same-Levi integral
and left translation in the normalized decomposition before Lemma A.6.1).
This is the change of variables underlying that decomposition when both
integrals are realized on smooth induction. Normalizing scalars and
meromorphic continuation lie outside the statement.

The source is `agikms-2410-13504-v3-pdf` with SHA-256
`7aef44234d64dd4ba0099989d20ad945b4d692287da4d29cff289862b2945b23`.

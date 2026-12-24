# Relative Weil choices and local elliptic SL₂ transfer

Take a nonsquare $d$ over a nontrivially normed field $F$ of characteristic
zero. Write $E=F[\sqrt d]$ and $T=E^1$. Assume the local class facts
`LocalClasses d`. For $u$ outside the norms, a continuous character $\chi$
of $E^\times$ extending the quadratic character, and an a-data scale $s$,
write $C$ for `topologicalChoice d u χ s`. Fix the pinning scale $t$.

`topologicalChoice_deltaZero` identifies the five-term `SL2.deltaZero`
with `tateDeltaZero` for any embedding into a separable closure. It uses
`topologicalChoice_spec` for the choice and base change, `SL2.cocycleLaw`
for the cocycle, and `tateDeltaZero_ls` for the product. This is the
elliptic SL₂ specialization of the comparison with Langlands and Shelstad,
*On the definition of transfer factors*, §§1.1, 2.5–2.6 and 3.5.
The equality includes zero extension off matching pairs. Applying it twice
with a common algebraic closure proves independence of $u,\chi,s$ at once.

For $L^2=\operatorname{normWeight}_d(-1)$, the regular transfer equation is
equivalent to

$$
 g(z)=\sum_{\delta} L^{-1}\Delta_0(C,v,t,z,\delta) O_\delta(f).
$$

Here $z\in T$ has nonzero $\sqrt d$ coordinate. The sum is `orbitSum` for
the supplied regular measures. Their parameter $b$ is independent of $u$.
`transfers_iff_topologicalChoice` applies `transfers_iff_ls` with the same
inputs as the product identity. `transfersRoot_iff_topologicalChoice` uses
`transfersRoot_iff` to give the equation on all lifts for `genuineEquiv hl g`.

The local choices discharge the class and character hypotheses via
`localStatement`. Over the reals, `realChoice` uses $u=-1$ and `realChi`,
the angular character. For a p-adic field with its canonical topology,
`padicNonNorm` uses `exists_nonNorm` and `padicChi` uses continuous
extension from the scalars by `exists_continuousChi_of_totallyDisconnected`.
These p-adic selections are noncanonical. The independence theorem applies
to every such selection.

For each choice, `topologicalChoice_agrees` gives the pinned and weighted
Labesse–Langlands comparisons using the square identities for `realLambda`
and `padicLambda`. The absolute value is ordinary over the reals and
residue-normalized in the p-adic case. For test functions, a non-norm $b$
and orbit measures compatible with the specified group and torus measures,
`realChoice_iff_eq_realTransfer` and `padicChoice_iff_eq_padicTransfer`
identify the displayed equation with equality to the respective transfer
operator on the entire torus. These follow by composing the regular transfer
equivalence with `transfers_iff_eq_realTransfer` and
`transfers_iff_eq_padicTransfer`.

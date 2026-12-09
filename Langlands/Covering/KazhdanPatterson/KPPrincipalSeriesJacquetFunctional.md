# Functionals on a genuine principal series through the Jacquet module

Let \(\tilde G\) be a Kazhdan–Patterson cover of \(\mathrm{GL}_r(F)\) over a
nonarchimedean local field \(F\), \(\tilde T\) the preimage of the diagonal
torus, \(N\) the unipotent radical of the covered Borel subgroup (the subgroup
`U` of `kpParabolicTriple σ D hn (BlockShape.singletons r)`) and \(V(R)\) the
genuine principal series of inducing data \(R\) (`R.principalSeries hn`). For a
Weyl element \(w\) with lift \(g_w\) write
\({}^{w}\omega(z)=\omega(g_w^{-1}zg_w)\) (`kpWeylTwist`) for the twist of the
central character \(\omega\) of \(R\), a character of the centre of
\(\tilde T\).

The module `KPPrincipalSeriesJacquetFunctional` proves the following local
statement, used in the factorization of the normalized long intertwining
operator of Kazhdan and Patterson (*Metaplectic forms*, Publ. Math. IHÉS 59,
1984, §II.1, p. 114).

## Results

- `isKPRegular_of_separates`: if the Weyl twists of \(\omega\) are pairwise
  distinct on a set \(Z\) of central elements of \(\tilde T\) (for all lifts of
  the Weyl elements), then \(\omega\) is regular (`IsKPRegular`): compare the
  twist by \(w\ne1\) with the twist by \(1\), which is \(\omega\)
  (`kpWeylTwist_one`).
- `kpPrincipalSeries_functional_eq_zero_of_mem_ker`: let the Weyl twists of the
  central character \(\omega\) of \(R\) be pairwise distinct on \(Z\), let
  \(g_0\) lift \(w_0\), and let \(I:V(R)\to V(R')\) be a nonzero intertwiner
  where \(R'\) has central character \({}^{w_0}\omega\). Let \(\Lambda\) be a
  linear functional on \(V(R)\) with
  \(\Lambda(\pi(u)x)=\Lambda(x)\) for \(u\in N\) and
  \[
  \delta_N^{-1/2}(z)\,\Lambda(\pi(z)x)={}^{w_0}\omega(z)\,\Lambda(x)
  \qquad(z\in Z),
  \]
  where \(\delta_N^{-1/2}\) is `inverseHalfModulus` of the parabolic triple.
  Then \(\Lambda(x)=0\) for every \(x\) with \(I x=0\).

## Proof

The twists are pairwise distinct, so \(\omega\) is regular. Let \(J\) be the
normalized Jacquet module of \(V(R)\) for \(N\) (`normalizedLocalizationFunctor`
of `trivialRadicalCharacter`), with \(z\cdot[x]=\delta_N^{-1/2}(z)[\pi(z)x]\).
Since \(\Lambda\) is \(N\)-invariant it factors through the quotient map
\(x\mapsto[x]\) as a functional \(\bar\Lambda\) on \(J\)
(`Jacquet.Localization.lift`). Let \(S\subseteq J\) be the image of
\(\ker I\) (`localizedSubrep`); it contains \([x]\).

Kazhdan–Patterson, Proposition I.2.1 at regular central character
(`kpBorelJacquet_splitting`, with `kpPrincipalBorelJacquet`) writes \(S\) as the
sum over the Weyl elements \(w\) of \(S\cap C_w\), where \(C_w\) is the space on
which the centre of \(\tilde T\) acts by \({}^{w}\omega\)
(`centralCharacterSpace`). It suffices that \(\bar\Lambda\) vanishes on each
\(S\cap C_w\).

- \(w=w_0\): \(S\) lies in the kernel of the map \(J(I)\) induced by \(I\)
  (`localizedSubrep_ker_le`). This kernel meets \(C_{w_0}\) only in \(0\): that
  is `kpBorelJacquet_le_and_ker_inf_eq_bot` (with `kpPrincipalBorelAdjunction`),
  the consequence of Kazhdan–Patterson, Lemma I.2.7, applied to the image of the
  nonzero \(I\), together with the exactness of the Jacquet functor and the
  splitting of Proposition I.2.1 at the regular character.
- \(w\ne w_0\): choose \(z\in Z\) with \({}^{w}\omega(z)\ne{}^{w_0}\omega(z)\).
  For \(\xi=[y]\in C_w\), applying \(\bar\Lambda\) to
  \(z\cdot\xi={}^{w}\omega(z)\xi\) gives
  \(\delta_N^{-1/2}(z)\Lambda(\pi(z)y)={}^{w}\omega(z)\Lambda(y)\), while the
  hypothesis gives \({}^{w_0}\omega(z)\Lambda(y)\) for the left side. Hence
  \(\Lambda(y)=0\).

# The modular character of the parabolic subgroup \(MAN\)

Let \(P\) be a parabolic pair of a linear real reductive group \(R\) with
group \(G\) and realization \(G\to\mathbb A^\times\). Let \(Z_G(A)\)
(`P.leviSubgroup`) be the centralizer of the split component \(\mathfrak a\),
\(M\) (`P.zeroLeviSubgroup`) its subgroup of elements on which every continuous
character \(Z_G(A)\to\mathbb R^\times\) squares to \(1\), \(N\)
(`P.nilradicalSubgroup`) the nilradical subgroup, and
\(Z_G(A)N=MAN\) the closed subgroup `P.inducingSubgroup` of `InductionExtension`.
Every \(s\in Z_G(A)N\) is \(s=zn\) with \(z=\) `P.inducingLevi s` \(\in Z_G(A)\)
and \(n\in N\), and \(z=m\exp(H)\) with \(m\in M\) and \(H=\) `P.splitCoord z`
\(\in\mathfrak a\) (`zeroLeviPart_mul_splitPartExp` in `ParabolicLanglands`).

## Main result

`ParabolicPair.modularCharacter_inducingSubgroup`: the modular character of
\(MAN\), in the orientation of Mathlib's `modularCharacter`, is
\[
  \Delta_{MAN}(m\exp(H)\,n)=e^{2\rho(H)},
\]
where \(\rho=\tfrac12\sum_{\alpha>0}(\dim\mathfrak g_\alpha)\alpha\) is `P.rho`.
In Knapp, *Representation Theory of Semisimple Groups* (1986), §VII.2,
printed pp. 169–170, this is the fact that the modular function of \(MAN\) is
\(man\mapsto a^{2\rho}\). The unitarity proof for normalized induction rests on
it.

## Intermediate results

The computation takes place in the image of \(Z_G(A)N\) in
\(\mathbb A^\times\), the closed subgroup \(Z_G(A)N_q\) (`P.parabolicUnits`
of `ParabolicContraction`). Here \(Z_G(A)\) is realized as `P.leviUnits`, and
\(N_q\) (`P.contractUnits`) is the contracting subgroup of \(q=\exp H_0\) for
the regular element \(H_0\).

- `lieSubmodule_contractUnits`: the Lie algebra of the closed linear group
  \(N_q\) is \(\mathfrak n\). This combines the Library's
  `lieSubmodule_contractionSubgroup` and
  `nilradical_eq_lieAlgebra_inf_contractionSpace`.
- Local compactness of \(Z_G(A)N_q\), \(Z_G(A)\) and \(N_q\): each is a closed
  linear group (`isExpLieAlgebra_of_isClosed`). In this file the subgroups of
  \(\mathbb A^\times\) carry their Borel σ-algebras through local instances.
- `isSemidirectDecomposition_parabolicUnits`: \(Z_G(A)N_q\) is the semidirect
  product of \(N_q\), which is normal, and \(Z_G(A)\). Its projection onto
  \(Z_G(A)\) is \(zn\mapsto z\) (`projection_parabolicUnits`), which is
  continuous.
- `modularCharacter_parabolicUnits_of_mem_contractUnits`: \(\Delta\) is
  trivial on \(N_q\). The modular character is a continuous homomorphism, so
  it is invariant under conjugation. Conjugating \(n\in N_q\) by
  \(q^{-m}\) tends to \(1\) as \(m\to\infty\), so \(\Delta(n)=\Delta(1)=1\).
- `modularCharacter_leviUnits_expUnit`: the modular character of \(Z_G(A)\)
  is \(1\) at \(\exp X\), \(X\in\mathfrak a\), because \(\exp X\) is central
  in \(Z_G(A)\) and the modular character is the Haar modulus of inner
  conjugation.
- `restrictCharacter_contractUnits_expUnit`: the Haar modulus of conjugation
  by \(\exp X\) on \(N_q\) is
  \(|\det\mathrm{Ad}(\exp X)|_{\mathfrak n}|=e^{2\rho(X)}\). This uses
  `IsExpLieAlgebra.mulEquivHaarChar_normalizerConj` from
  `ExponentialEquivHaarChar` and `det_unitConjugation_nilradical` from
  `ParabolicRootTrace`.
- `modularCharacter_parabolicUnits_expUnit`: in the semidirect product the
  modular character at a Levi element is the Levi modular character times the
  Haar modulus of its conjugation on the normal factor. This is the Library's
  `IsSemidirectDecomposition.modularCharacter_levi`. At \(\exp X\) it gives
  \(1\cdot e^{2\rho(X)}\).
- `inducingEquiv`: the realization map identifies \(Z_G(A)N\subseteq G\) with
  \(Z_G(A)N_q\subseteq\mathbb A^\times\) as topological groups, because the
  realization is a topological embedding onto a closed subgroup. Hence
  \(Z_G(A)N\) is locally compact, and the two modular characters correspond
  (`modularCharacter_inducingEquiv`).
- `modularCharacter_inducing_of_mem_nilradicalSubgroup` and
  `modularCharacter_inducing_splitPartExp` transport the two computations
  above to \(N\) and to \(\exp H\in A\).
- `modularCharacter_inducing_of_mem_zeroLeviSubgroup`: \(\Delta\) is trivial
  on \(M\). The restriction of \(\Delta\) to \(Z_G(A)\)
  (`leviModularCharacter`) is a continuous character with values in
  \(\mathbb R_{>0}\subseteq\mathbb R^\times\). By the definition of \(M\) its
  square is \(1\) on \(M\), and a positive number with square \(1\) is \(1\).

The main result follows by writing \(s=m\cdot\exp(H)\cdot n\) and multiplying
the three values.

# Lower coefficients on source chart tensors

The chart formula applies the composed coefficient identity of
`CompactProductCoefficientComparison` to the lower compact picture. Its underlying
coefficient map is Waldspurger's \(E^{M'}_{M'\cap s\cdot P}\) in Proposition V.1.1, printed
pp. 288–290. The source and target charts use the compact realizations of IV.1, printed
pp. 276–277.

## Data of the c-value formulas

The formulas in `Langlands.HarishChandraSchwartz.WeakExpansion` have the data of `CExtensionAtSignedTensorStatement` (module `RationalWeakExpansionCValueTensor`). These are
a connected reductive group with a maximal split torus, a generic cocharacter, standard
cocharacters \(\zeta\), \(\zeta'\) for the root subsets of `I` and `I'`, a normalizer lift
`n` with `hn`, the compact open `K` with `hK` and `hPK`, `hRefl`, `hCST`, an irreducible
admissible representation \(\pi\) of the standard Levi, and a lower density package `PM`.

Write \(C_S\) and \(C_S^\vee\) for the compact pictures (`CompactInductionPicture`) of the
source induction of \(\pi\) and of its contragredient, and \(C_T\), \(C_T^\vee\) for those of
the lower induction of the pulled-back representation \(A_s=\pi\circ e_s^{-1}\) and of the
pullback of the contragredient. Write \(\operatorname{source}\) for the inverse of the source
compact chart `cCompactSourceChart`, written \(\operatorname{chart}_S\), and
\(\operatorname{target}\) for `cCompactTargetMap`.

For a unitary character \(z\), \(z_1\) is \(z\) seen as an unramified character, and \(x_z\)
is its transported parameter, the inverse of `unramifiedCharactersHomeomorph` applied to
\(z_1\). Let \(\sigma\) be `lowerUnramifiedCharacterConjugation`, \(\kappa_T\) and
\(\kappa_T^\vee\) the compact pictures of the lower induction of \(A_s\) and of its dual at
\(\sigma(z_1)\), and \(\delta\) the compact-picture transport of the inverse of the comparison
`contragredientPullbackIso`. Let \(\lambda_\gamma\) be the inverse of
`RationalDynamicSource.gammaReal` for \(\zeta'\). The lower coefficient of \(X\) at \(m\) is
`lowerCompactCoefficient z X m`, written \(\operatorname{lowerCoeff}_z(X)(m)\). It is the
probability-normalized coefficient map of \(A_s\) twisted by \(\sigma(z_1)\) composed with the
inverse compact product picture. Here \(m\) is a rational point of the lower ambient group.

## The chart form

`cValue_chartS_tmul` concerns a unitary character \(z\), a `CExtensionAt` \(C\) at \(z\), and
linear maps \(P:C_S\to C_T\), \(Q:C_S^\vee\to C_T^\vee\) with
\[
C.\mathrm{value}=\operatorname{target}\circ(P\otimes Q)\circ\operatorname{source}
\qquad(\texttt{hC}).
\]
It states \(C.\mathrm{value}(\operatorname{chart}_S(a\otimes b))=\operatorname{target}(Pa\otimes Qb)\).
The proof evaluates `hC`, cancels the source chart against its inverse and applies
`TensorProduct.map_tmul`.

`CValueChartCoefficientStatement` states, and `cValueChartCoefficient` proves, the following.
For every unitary character \(z\), every `CExtensionAt` \(C\) at \(z\) and all linear maps
\(P\), \(Q\) as above satisfying `hC`, all \(a\in C_S\), \(b\in C_S^\vee\) and every \(m\),
\[
\operatorname{lowerCoeff}_z\bigl(C.\mathrm{value}(\operatorname{chart}_S(a\otimes b))\bigr)(m)
 =\lambda_\gamma\int_{K'}\Bigl\langle
   (\kappa^\vee_{T,\sigma z_1})^{-1}\bigl(\delta(Q b)\bigr)(k),\
   \kappa_{T,\sigma z_1}^{-1}\bigl(P a\bigr)(km)\Bigr\rangle\,d\kappa'(k).
\]
Here the pairing is `smoothDualPairing` of the twist of \(A_s\) by \(\sigma(z_1)\), the
functions are evaluated by `Induction.eval`, and \(\kappa'\) is the Haar probability
`CompactInduction.measure` on the lower compact open subgroup \(K'\).

The proof has three steps. `cValue_chartS_tmul` writes the value as
\(\operatorname{target}(Pa\otimes Qb)\). `cCompactTargetMap_tmul` writes the latter as
\(\lambda_\gamma\) times the lower product chart at \(1\) of \(Pa\otimes\delta(Qb)\), and
`linearMap_locallyConstant_smul_apply` moves the scalar out of the coefficient. Finally,
`coefficientMap_comp_compactProductChart` on the lower group, with the lower unimodularity and
the modulus of the lower parabolic, evaluates the coefficient. The proof unfolds
`lowerCompactCoefficient` to identify its composition with the left side of this integral
formula, then multiplies the equality by the inverse gamma.

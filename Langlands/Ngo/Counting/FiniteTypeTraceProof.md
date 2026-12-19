# Character traces for finite type schemes from equivariant localization

The module proves [`FiniteTypeTraceStatement`](FiniteTypeTrace.md), the
conditional form of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§8.1, Proposition 8.1.6, pp. 136–140, for a scheme \(X\) of finite type over
a finite field \(k\) that need not be separated. The theorem
`finiteTypeTrace_of_localization` derives the statement from
[`LocalizationStatement`](Localization.md), and `finiteTypeTrace` applies it
to the Library's proof [`localization`](LocalizationProof.md) of that
statement.

Fix the compact support extension \(D\), assumed to satisfy
`AgreesOnSeparated` and `HasLocalization`, the group \(G\) and its action on
\(X\). Write \(P=G(\bar k)\), \(M=X(\bar k)\), \(c:P\to B\) for the
component projection and \(\sigma,\tau,\varphi\) for geometric Frobenius on
\(P,M,B\). `LocalizationStatement` gives two things.

* In each degree \(i\) a representation \(\rho_i\) of \(B\) on \(D.H(X,i)\)
  with \(\rho_i(c(p))=T_p\), the pullback by translation `D.translation`, and
  \(F_X\rho_i(c(p))=\rho_i(c(\sigma p))F_X\).
* For every \(p\in P\) and \(n>0\), finiteness of
  \(M_{p,n}=\{x\in M\mid p\cdot\tau^n x=x\}\) (`DegreeFixedTwist`) and
  \[
  |M_{p,n}|=\sum_i(-1)^i\operatorname{Tr}(T_{p^{-1}}F_X^n\mid D.H(X,i)).
  \]

[`schemeAverage`](SchemeAverageProof.md), which needs no separatedness,
gives a `Fintype` structure on \(B\), finiteness of `SchemeTwists` and the
component average in degree one. [`pointComponents`](../../GroupScheme/FiniteFieldTorsorPoint/PointComponentsProof.md)
gives surjectivity of \(c\) and \(c\sigma=\varphi c\). Fix a section \(t\)
of \(c\).

## Restriction of Frobenius to a character space

`characterRestriction` treats a component character \(\kappa\) with
\(\kappa(c(\sigma p))=\kappa(c(p))\). By surjectivity of \(c\) this means
\(\kappa\varphi=\kappa\), and the covariance becomes
\(F_X\rho_i(b)=\rho_i(\varphi b)F_X\) for all \(b\in B\). Surjectivity also
identifies `D.characterSpace` for \(\kappa\circ c\), an intersection of
eigenspaces of the \(T_p\) over all \(p\in P\), with the simultaneous
\(\kappa\)-eigenspace of \(\rho_i\) over \(B\).

The fields `finite`, `bounded` and `bijective` of `CompactExtension` make
each \(D.H(X,i)\) finite dimensional, zero outside a finite set \(s\) of
degrees, and \(F_X\) a linear automorphism. As in
[`degreeScheme`](DegreeSchemeProof.md), `gradedCharacterRestriction`
restricts \(F_X\) once by `FiniteCharacter.restrict` to automorphisms
\(R_i\) of the character spaces, which gives `IsCharacterFrobenius`.
`alternatingTrace_finset` reduces both `finsum` expressions to sums over
\(s\), and
[`alternatingTraceSum_restrict`](../../Representation/Finite/CharacterTraceSumProof.md)
gives for every \(n\)
\[
\frac1{|B|}\sum_{b\in B}\kappa(b)\sum_i(-1)^i
\operatorname{Tr}(T_{t(b)^{-1}}F_X^n)=\sum_i(-1)^i\operatorname{Tr}(R_i^n),
\]
using \(\rho_i(b^{-1})=\rho_i(c(t(b)^{-1}))=T_{t(b)^{-1}}\). The right side
is `degreeCharacterTrace` for \(R\) and \(n\).

## All positive degrees

For \(n>0\), [`degreeNeutral`](DegreeNeutralProof.md) gives the Lang
surjectivity on \(\ker c\) for \(\sigma^n\) and finiteness of
\((\ker c)^{\sigma^n}\). Together with the finiteness of the
\(M_{t(b),n}\) from localization, [`componentAverage`](ComponentAverage.md)
applies to \(\sigma^n,\tau^n\) and \(\varphi^n\), using \(c\sigma^n=\varphi^nc\).
It gives finiteness of `DegreeTwists` in every positive degree and, for
\(\kappa\) as above (so \(\kappa\varphi^n=\kappa\)),
\[
\texttt{degreeMass}=\frac1{|B|}\sum_{b\in B}\kappa(b)|M_{t(b),n}|.
\]
Substituting the localization count for \(|M_{t(b),n}|\) and the identity
of the previous section gives the first formula, with the same \(R\) for
every \(n\).

## Rational quotient objects

The stabilizers are handled by `finiteTypeStabilizers`. Since \(X\) is
locally of finite type over a field and quasi-compact, it is a Noetherian
scheme, so its underlying space is Noetherian and the diagonal of \(X/k\) is
quasi-compact by `quasiCompact_of_noetherianSpace_source`. The stabilizer in
\(G\times_kX\) is the base change of this diagonal along the action graph
(`isPullback_stab_left`), hence quasi-compact over \(G\times_kX\). Composing
with \(G\times_kX\to X\), a base change of the quasi-compact map
\(G\to\operatorname{Spec}k\), the stabilizer is quasi-compact over \(X\), and
so are its fibres at geometric points. This replaces the separatedness used
in [`quotientTrace`](QuotientTraceProof.md).

[`quotientTwists`](QuotientTwistsProof.md) then gives smoothness of the
point module, an equivalence \(e\) of the quotient groupoid with
`SchemeTwists`, sections \(s_A\) and the class \(\mathrm{cl}\) satisfying
`IsTorsorClass`. Finiteness transfers along \(e\) by `IsFinite.of_equivalence`.
For a character \(\kappa\) of \(H^1\), [`pointCharacter`](PointCharacterProof.md)
gives a component lift \(\chi\); \(B\) is finite, hence finitely generated.
As in `quotientTrace`, the cocycle of \(s_A\) evaluated at Frobenius is the
twist of \(e(A)\), so `torsorWeight` for \(\kappa\) is the pullback of
`twistWeight` for \(\chi\circ c\), and `weightedCard_pullback` identifies the
two weighted cardinalities. The degree one average of `schemeAverage`, the
localization count with \(n=1\) (where \(\tau^1=\tau\)) and the restriction
for \(\chi\) at \(n=1\) give
\[
|G^0(k)|\sum_{[A]}\frac{\kappa(\mathrm{cl}(A))}{|\operatorname{Aut}A|}
=\sum_i(-1)^i\operatorname{Tr}(R_i\mid D.H(X,i)_{\chi\circ c}).
\]

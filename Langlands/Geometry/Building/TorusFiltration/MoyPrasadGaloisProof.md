# Galois compatibility of the torus Moy–Prasad comparisons

`minimalCongruentMoyPrasadGalois` proves
`MinimalCongruentMoyPrasadGaloisStatement`. Let \(F\) be a
nonarchimedean local field, \(K\) its maximal unramified extension, and
\(S\) an \(F\)-torus with \(T=S_K\). The group
\(\operatorname{Gal}(K/F)\) acts on \(T(K)\) and on the Lie algebra of
\(T\) through the coefficients.

1. For \(1\le r\le s\le r+\lfloor r\rfloor\), the integer-shift
   homomorphism `minimalCongruentMoyPrasad` from \(T(K)_r/T(K)_s\) to
   \(\mathfrak t(K)_r/\mathfrak t(K)_s\) commutes with every
   \(\sigma\in\operatorname{Gal}(K/F)\) on representatives. The
   homomorphism is formed from given proofs of
   `CongruenceModelLieLatticeStatement` and
   `CongruenceLieFunctorialityStatement`, over which the clause is
   quantified.
2. For \(0<r<s\), \(s\le r+1\), \(s\le 2r\), there is an isomorphism
   \(T(K)_r/T(K)_s\cong\mathfrak t(K)_r/\mathfrak t(K)_s\) commuting with
   \(\operatorname{Gal}(K/F)\) in the same sense.

`minimalCongruentMoyPrasadGalois_of_statements` derives the statement
from four others: `MinimalCongruentUnramifiedDescentStatement`,
`MinimalCongruentKernelImageStatement`,
`MinimalCongruentResiduePowerStatement` and
`CongruenceModelLieLatticeStatement`. The unconditional theorem inserts
their proofs `minimalCongruentUnramifiedDescentStatement`,
`minimalCongruentKernelImage`, `minimalCongruentResiduePower` and
`IntegralModel.congruenceModelLieLattice`.

## Proof

The first clause uses `minimalCongruentMoyPrasad_integer_galois` with
the descent statement. The map `torusGenericLieConjugate` agrees by
definition with `Lie.baseChangeGaloisEquiv` transported by
`GenericLie.equiv`. The proof transports along this equality and works
with a variable homomorphism \(m\) equal to `minimalCongruentMoyPrasad`.
Applying the resulting lemma to the homomorphism in the target reduces
the comparison of the two expressions for the homomorphism to a
reflexive equality before evaluating either on a quotient class.

The second clause applies `minimalCongruentMoyPrasad_shallow_galois`.
The proof uses the special-fibre cokernel of the two descended models
to compare the quotients with the coefficient action.
[Shallow comparison proof](MoyPrasadShallowGalois.md)

## Source

Kaletha and Prasad, *Bruhat–Tits Theory: A New Approach* (2023),
Propositions B.10.16 and B.10.17, printed pp. 694–695 (PDF pp. 725–726),
registered as `kaletha-prasad-2023-bruhat-tits-new-approach`, SHA-256
`05ad9a284a2577b34d1a270228b74dfb28f520561ae7772d8f38dddb78938732`.
The second clause uses the bound \(s\le 2r\) from the Library's
correction to the depth range of B.10.17.
[Statement and depth bound](MoyPrasadStatements.md#4-corrected-kp-proposition-b1017--minimalcongruentquotientisostatement)

The descent of the minimal congruent models to \(F\) is Remark B.10.15
in the authors' corrections of 1 November 2024, PDF p. 50, registered as
`kaletha-prasad-2024-corrections`, SHA-256
`23293f51e58d5ceecb91f834743f68058b98431797d2531142415d013fdf61ed`.

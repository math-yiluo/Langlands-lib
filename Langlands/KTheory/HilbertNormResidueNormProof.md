# Proof of the norm compatibility of the arithmetic Hilbert symbol

The theorem `Langlands.KTheory.hilbertNormResidueNorm` proves the statement
`Langlands.KTheory.HilbertNormResidueNormStatement.{u, v}` of the module
`Langlands.KTheory.HilbertNormResidueNormStatement`, at arbitrary universe
levels `u` and `v` and with no further hypothesis. Let \(K\) be a
nonarchimedean local field and \(K'\) a finite separable extension of \(K\)
that is a nonarchimedean local field whose valuation extends that of \(K\),
both containing a primitive \(n\)-th root of unity with \(n\) positive. For
every unit \(a\) of \(K'\) and every unit \(b\) of \(K\),
\[
(a,b)_{K'} = (N_{K'/K}\,a,\ b)_K
\]
in \(K'\), where \((-,-)\) is the arithmetic symbol `hilbertNormResidue`,
\(b\) is regarded as a unit of \(K'\) through `Units.map (algebraMap K K')`,
the right side is mapped into \(K'\) by `algebraMap K K'`, and the norm is
`Langlands.LocalClassField.normUnits K K'`.

## The implemented proof

Write \(b'\) for the image of \(b\) in \(K'\). Let \(E\) be the radical field
of \(b'\) over \(K'\), the splitting field of \(X^n-b'\) in an algebraic
closure of \(K'\), and \(R\) the radical field of \(b\) over \(K\)
(`radicalField`). Both are finite abelian extensions of their base fields,
because the base fields contain a primitive \(n\)-th root of unity
(`isAbelianGalois_radicalField`). The field \(E\) is made a \(K\)-algebra
through \(K'\), so that \(K\subseteq K'\subseteq E\) is a scalar tower.

The binomial \(X^n-b\) splits in \(E\): the field \(E\) contains the chosen
root of \(X^n-b'\) (`rootOfSplitsXPowSubC`), whose \(n\)-th power is the image
of \(b\), and it contains the image of a primitive \(n\)-th root of unity of
\(K\), so `X_pow_sub_C_splits_of_isPrimitiveRoot` applies. Since \(R\) is a
splitting field of \(X^n-b\) over \(K\), `IsSplittingField.lift` gives a
\(K\)-embedding \(\iota\colon R\to E\), which makes \(K\subseteq R\subseteq E\)
a second scalar tower.

Let \(\beta\in R\) be the chosen root of \(X^n-b\), so that
\(\iota(\beta)^n=b'\) in \(E\). Let \(\sigma\) be the arithmetic Artin
automorphism of \(a\) for \(E/K'\) and \(\tau\) that of \(N_{K'/K}a\) for
\(R/K\) (`arithmeticFiniteArtin`). The quotient formula
`algebraMap_hilbertNormResidue`, applied over \(K'\) to the root
\(\iota(\beta)\) in \(E\) and over \(K\) to the root \(\beta\) in \(R\), gives
\[
(a,b)_{K'}=\frac{\sigma(\iota\beta)}{\iota\beta}\ \text{in }E,
\qquad
(N_{K'/K}a,b)_K=\frac{\tau(\beta)}{\beta}\ \text{in }R.
\]
The norm compatibility of the local Artin map,
`Langlands.ClassFieldTheory.Local.Artin.restrictNormalHom_arithmeticFiniteArtin_normUnits`
applied to the towers \(K\subseteq K'\subseteq E\) and
\(K\subseteq R\subseteq E\), says that \(\tau\) is the restriction to \(R\)
of \(\sigma\) viewed as a \(K\)-automorphism of \(E\)
(`AlgEquiv.restrictScalarsHom`, `AlgEquiv.restrictNormalHom`). By
`AlgEquiv.restrictNormal_commutes`, \(\iota(\tau\beta)=\sigma(\iota\beta)\).
Mapping the second quotient into \(E\) through \(\iota\) (`map_div₀`) and
using that the image of the symbol over \(K\) in \(E\) is the same through
\(K'\) and through \(R\) (the two scalar towers), both sides of the identity
have the same image in \(E\). Injectivity of \(K'\to E\) gives the identity
in \(K'\).

The proof uses only the Library's local reciprocity results through
`restrictNormalHom_arithmeticFiniteArtin_normUnits`; no cohomological
corestriction appears.

## Source

Serre, *Local Fields* (1979), Chapter XIV, §2 (`serre-1979-local-fields`).
Proposition 6 (printed p. 208) writes Serre's symbol as
\((a,b)_v=s_b(\alpha)/\alpha\), with \(\alpha\) an \(n\)-th root of \(a\) and
\(s_b\) the reciprocity image of \(b\), so the two entries are in the
opposite order to `hilbertNormResidue`. Exercise 4 (printed p. 209) asks for
\(\operatorname{Cor}(a,c)_L=(a,Nc)_K\) for \(a\in K^\times\), \(c\in
L^\times\) and a finite separable extension \(L/K\), and for the analogous
formulas for the symbols \((a,b)_v\). With the entries exchanged, the
analogue \((a,c)_{v,L}=(a,Nc)_{v,K}\) is the identity proved here, Serre's
\(c\in L^\times\) and \(a\in K^\times\) playing the roles of \(a\in K'^\times\)
and \(b\in K^\times\). Serre's exercise suggests a cohomological route
through corestriction; the Lean proof above instead compares the two Artin
automorphisms on one \(n\)-th root of \(b\).

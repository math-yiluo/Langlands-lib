# Norm compatibility of the arithmetic Hilbert symbol

`HilbertNormResidueNormStatement` says that the arithmetic Hilbert symbol
is compatible with norms in its first entry. Let \(K\) be a
nonarchimedean local field and \(K'\) a finite separable extension of
\(K\) that is itself a nonarchimedean local field, whose valuation extends
that of \(K\) (`Valuation.HasExtension` for the two `ValuativeRel`
valuations). Suppose both fields contain a primitive \(n\)-th root of
unity, with \(n\) positive. For every unit \(a\) of \(K'\) and every unit
\(b\) of \(K\),
\[
(a,b)_{K'} = (N_{K'/K}\,a,\ b)_K
\]
in \(K'\). Here \((-,-)_K\) is `hilbertNormResidue` over \(K\), the
right side is mapped into \(K'\) by `algebraMap K K'`, and \(b\) is
regarded as a unit of \(K'\) on the left through
`Units.map (algebraMap K K')`. The norm is the determinant norm
`Langlands.LocalClassField.normUnits K K'`. The field universes of \(K\)
and \(K'\) are independent, and each field carries its own `ValuativeRel`,
topology and `IsNonarchimedeanLocalField` instance.

The two primitive-root hypotheses `hζ` and `hζ'` are separate arguments
because `hilbertNormResidue` takes one over each field. The second follows
from the first through the injective map `algebraMap K K'`, so it adds no
restriction; being a proof of a proposition, it does not affect the value
of the symbol.

The symbol `hilbertNormResidue hζ a b` lets the arithmetic Artin
automorphism of \(a\) act on an \(n\)-th root \(\beta\) of \(b\) and takes
the quotient by \(\beta\). The identity is the expected consequence of the
norm compatibility of local reciprocity: if \(E/K\) is finite abelian
and \(E'=EK'\), the Artin automorphism of \(a\) for \(E'/K'\) restricts on
\(E\) to the Artin automorphism of \(N_{K'/K}\,a\) for \(E/K\). Taking for
\(E\) a field containing \(\beta\), both sides are computed on the same
root \(\beta\). This file states the identity and does not prove
it.

## Source

Serre, *Local Fields* (1979), Chapter XIV, §2, Proposition 6 (printed
p. 208, PDF p. 213), writes his symbol \((a,b)_v\) as
\(s_b(\alpha)/\alpha\), where \(\alpha\) is an \(n\)-th root of \(a\) and
\(s_b\) is the reciprocity image of \(b\). His symbol therefore has the two
entries in the opposite order to `hilbertNormResidue`. Exercise 4 of the
same section (printed p. 209, PDF p. 214) asks for the formula
\(\operatorname{Cor}(a,c)_L = (a, Nc)_K\) for \(a\in K^\times\) and
\(c\in L^\times\) for a finite separable extension \(L/K\), and for the
analogous formulas for the symbols \((a,b)_v\). For the second formula
the analogue is \((a,c)_{v,L} = (a,Nc)_{v,K}\). After exchanging the
entries, this is the identity stated here, with Serre's
\(c\in L^\times\) and \(a\in K^\times\) in the roles of the unit \(a\) of
\(K'\) and the unit \(b\) of \(K\). Inverting the symbols on both sides preserves
the identity, so it does not depend on the choice between the arithmetic
and geometric normalization of the Artin map.

The registered source is `serre-1979-local-fields`.

# Local-global unitary conjugacy for rational Harris similitudes

Let \(g\) be the underlying unit of a rational Harris similitude in a division
algebra with involution \(\sigma\). Suppose \(a\sigma(a)\) commutes with \(g\).
The theorem `CentralSimpleUnitaryData.isUnitaryConj_of_isUnitaryConjAtEveryPlace`
shows that \(g\) and \(a^{-1}ga\) are rationally conjugate by a unitary element if
they are unitarily conjugate at every place of the totally real field \(E\).

The Gram criterion `AlgebraInvolution.unitaryConjugate_iff_leftGram_congr` turns
local conjugacy into the equation \(a\sigma(a)=c_v\sigma(c_v)\), where \(c_v\)
commutes with \(g\). Write \(S=F[g]\), \(S_0=S^\sigma\) and \(B=Z_A(g)\).
The Gram element is an involution-fixed unit of \(B\). Flat base change
identifies the units of \(E_v\otimes_E B\) with the units of
\(E_v\otimes_E A\) that commute with \(g\), so each local equation holds in the
scalar extension of \(B\).

For each place \(w\) of \(S_0\), use the solution over the restricted place
\(v\) of \(E\). The map
\(E_v\otimes_E B\to(S_0)_w\otimes_{S_0} B\) sends \(r\otimes b\) to
\(f(r)\otimes b\), where \(f\) is the extension map of completions. It
intertwines the involutions and transfers the Gram equation to \(w\).
The algebra \(B\) is central simple over \(S\) and its involution acts on \(S\)
by the nontrivial automorphism of \(S/S_0\). Landherr's theorem gives the
rational solution \(c\in B^\times\). The same Gram criterion then gives the
rational unitary conjugacy.

This is a consequence of the Gram criterion and Landherr's theorem, applied
to the centralizer over its own fixed field.
[Landherr's theorem over number fields](../../Algebra/CentralSimple/NumberFieldLandherr.md)

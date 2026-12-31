# Normalized same-Levi operators on the imaginary axis for split Sp and odd SO

`Langlands.Endoscopy.GenericIntertwining.SplitBCNormalizedAxisStatement`
states existence of holomorphic values and Arthur's multiplicative law for
tempered parameters. The field \(F\) is \(p\)-adic. The ambient group is
\(\mathrm{Sp}_{2n}(F)\) or \(\mathrm{SO}_{2n+1}(F)\) with standard Levi
\(M\) determined by cuts \(c\). Write \(S\) for the set of parabolic
decompositions `parabolicsWithLevi` for this standard family and \(M\).

## The value and its laws

Let \(\pi_s\) be `unramifiedTwist` by the vector of orders of all block
determinants `splitBCBlockValuation`, using the residue cardinality \(q\).
Thus a block determinant of order \(a\) contributes \(q^{-a s_i}\).
For every \(s_0\) with \(\operatorname{Re}(s_{0,i})=0\) for all \(i\), set
\[
 R=\texttt{SameLeviFamily.normalizedValue}\ K\ S\ \pi_\bullet\ J\ r\ s_0 .
\]

The first conclusion is `IsNormalizedValue` for this very \(R\).
It asserts that on \(S\times S\), \(R\) is the value at \(s_0\) of a
family holomorphic on flat sections in the compact picture of \(K\).
On an open subset dense in a neighborhood of \(s_0\) its entries equal
\(r_s(Q,Q')^{-1}J_s(Q,Q')\). Thus existence is part of the conclusion,
and the zero default of the selection function is unnecessary. The selected
family extends by zero off \(S\times S\). The prescription allows a
removable singularity in the quotient.

The second conclusion, `SameLeviFamily.SourceAxisLaws`, gives
\[
 R(Q,Q) f=f,\qquad R(Q',Q'')\circ R(Q,Q')=R(Q,Q'')
\]
for all sections in the first equality and all \(Q,Q',Q''\in S\).
The second equality is `MultiplicativeOn S`. The notation \(R(Q,Q')\)
puts the source first, so this entry is Arthur's \(R_{Q'\mid Q}\).

## Input data

The subgroup \(K\) is compact open and \(G=QK\) for every \(Q\in S\).
The family \(J\) is meromorphic on flat sections and agrees for each
pair on a nonempty open set with the integral over
\((N_Q\cap N_{Q'})\backslash N_{Q'}\). Its measure
`splitBCArthurMeasure` uses the Chevalley vectors and the measure
self-dual for the chosen additive character. `IsBaseCharacter` identifies
that character with the one used in the normalizing factors.

`SplitBC.IsTemperedLeviParameter` identifies the actual inducing model
with the tensor product of the general linear blocks and an occurrence
in the residual tempered packet. Each general linear parameter uses
`GLNormalization.artinMap F cGL` for a full geometric correspondence
`cGL`. The standard parameter of the residual packet supplies \(X_0\).
`BlockPairs` uses these same weight spaces in the mixed tensors and
signed squares, taking the dual of the geometric Weil–Deligne pair.
`ExponentsMatch` tests the exponents on split central cocharacters
at a uniformizer. The scalar \(r\) is `normalizingFactor` with
`frameWeightData`. Its factors at weight exponent \(t\) are
\(L(t,A)\epsilon(t+1/2,A,\psi)/(\epsilon(t,A,\psi)L(1+t,A))\),
using geometric Frobenius and the local constant system in `C`.

Write \(N=2n+1\) for Sp and \(N=2n\) for odd SO. Each classification
input has strict bound \(N\). `TemperedStandardLiftBelow` and
`ComponentTemperedPacketsBelow` give the standard transfer and packet
conditions. `SplitBC.TemperedInductionBelow` requires uniqueness of the
standard class and a compatible discrete or induced realization.
`SplitBCGenericGlobalizationBelow` gives discrete globalization with
generic global parameter and `IsLocalGlobalCompatible` relates its
localization to the same packet system and point identifications.
For the family in this globalization, `IsGenericGlobalParameter` gives
\(0<N_j\) for each constituent. These proofs supply the positive
degree arguments of `IsGLParameterOf` in the compatibility condition.
In standard degree zero the family may be empty. A
proper Levi has residual degree \(N-2c.\mathrm{last}<N\). No Whittaker
condition is required on the residual member.

## Source and scope

J. Arthur, *The endoscopic classification of representations: orthogonal
and symplectic groups* (2013), Theorems 1.5.1–2, pp. 42 and 46, and §2.3,
pp. 80–86. Formula (2.3.8) defines the normalized operator. Proposition
2.3.1 gives analyticity at imaginary parameters and (2.3.9).
The diagonal comes from the integral over the trivial quotient and the
empty product of factors. This module states these assertions for the
tempered case without proving them. It contains no adjoint assertion.

Literature `arthur-2013-endoscopic-classification`, PDF pp. 58, 62,
96–102, SHA-256 `a6a625b1141e05d401b423d04709a5d72c638d4e452c87b98796750a05bf9c6d`.

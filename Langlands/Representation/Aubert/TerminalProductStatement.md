# Opposite induction on the last quotients of the GL cut complexes

`Langlands.Aubert.ActualCutComplex.TerminalProductStatement` states the
positive-rank binary specialization of AGIKMS, *Local intertwining relations
and co-tempered A-packets of classical groups*, arXiv 2410.13504v3,
Theorem B.2.3(5), printed p. 159, in the matrix cut model. The terminal
quotient convention comes from Definition B.2.2 on p. 158. This is a
statement only.

Fix the field and its topological data. Let \(A,B\) be finite-length
smooth complex representations of \(\mathrm{GL}_a,\mathrm{GL}_b\) for
\(a,b>0\). For each factor assume it is a subquotient of normalized
induction of a finite-length quasicuspidal representation of a block Levi.
Write \(S,T\) for the corresponding shapes and
\(i=\ell(S)-1,\ j=\ell(T)-1\). Denote the quotient of degree \(k\) of
the actual cut complex by the incoming image by \(H_k\), with \(H_0\)
equal to degree zero. The assertion is the existence of an equivariant
linear isomorphism
\[
 H_{i+j+1}(A\times B)\ \simeq\ H_j(B)\times H_i(A).
\]

The product denotes normalized induction for the upper two-block
parabolic. The combined supporting shape has \(\ell(S)+\ell(T)\) blocks,
which accounts for the extra cut in \(i+j+1\). The formula writes the
opposite parabolic of Theorem B.2.3(5) as an upper parabolic by exchanging
the two coordinate blocks. Each factor then carries its own terminal
quotient. `Derivative.generalLinearRankCast` only transports the total
rank from \(b+a\) to \(a+b\).

The isomorphism concerns ordinary representations, including reducible
ones. Neither naturality in the factors nor a comparison of twisted actions
is asserted. In particular the equality of classes alone would lose the
extension information used in AGIKMS Proposition 4.5.2, pp. 94–95.

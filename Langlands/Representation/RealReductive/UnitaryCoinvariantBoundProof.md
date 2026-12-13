# Nonnegative real parts on the ordinary nilradical quotient

`unitaryCoinvariantBound` proves `UnitaryCoinvariantBoundStatement`. This is the bounded-coefficient case of Wallach, *Real Reductive Groups I* (1988), §5.5.2, printed pp. 152–153, with the sign convention of §4.3.5, p. 116. The proof implements the change of sign through the Hermitian pairing of normalized induced representations.

Let \(H\) be in the closed positive chamber and let the nonzero transpose eigenfunctional satisfy \(f(Hx)=c f(x)\) and annihilate \(\mathfrak nX\). Connectedness gives inner type. The proof uses three intermediate modules.

1. `UnitaryCoinvariantPrincipal` preserves the prescribed eigenvalue in an irreducible Levi quotient and obtains a nonzero map into normalized induction of parameter \(\nu\) with \(c=\nu(H)+\rho(H)\). Unitarizability gives a nonzero vector in the induction of parameter \(\eta=-\overline\nu\) against which all Harish-Chandra coefficients are bounded.
2. `UnitaryCoinvariantShift` moves the parameter into the open cone by multiplication with an even power of the nilradical coefficient determinant, keeping track of the exact factor on split rays.
3. `UnitaryCoinvariantLimit` uses the nonzero opposite intertwiner and the normalized coefficient limit to deduce \(\operatorname{Re}\eta(Y)\le\rho(Y)\) for every strictly positive \(Y\).

The inequality defines a closed set by continuity of the two real-linear forms. The chamber closure lemma in `ChamberExpansionExponentComparison` approximates \(H\) by \(H+tH_{\mathrm{reg}}\) for positive \(t\) tending to zero. This includes walls and split central directions, even when the positive root set is empty. At \(H\) the inequality gives
\[
 0\le \operatorname{Re}\nu(H)+\rho(H)=\operatorname{Re}c.
\]
Thus the normalization shift has canceled in the bound for the original transpose action.

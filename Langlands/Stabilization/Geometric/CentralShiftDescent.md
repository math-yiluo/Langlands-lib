# Central shifts and descent at the original place set

Arthur, *A stable trace formula III*, §2, proof of Lemma 2.1 (pp. 16–18),
uses a central translation to reduce the difference of the elliptic
coefficients and the residual coefficient to the unipotent set. This
module derives the two descent laws used by `UnipotentComparison` at
$V=S$. It takes the noncentral comparison of *A stable trace formula II*,
Proposition 2.1, as input. The argument for central elements uses
compatible shifts of the full recursion. In particular it does not apply
II, Corollary 2.2(b), beyond the stable subset in (2.9).

## From shifts to coefficients

`BasisTransport.Realizes` requires a self-transport of the two distribution
bases whose map on parts over the identity is multiplication by the chosen
bounded central representative. Its test map must invert the prescribed
pullback. `CoefficientSystem.EllipticShifts.Realizes` asks that each class
have such a transport in the family of compatible shifts of
`EllipticShiftRecursion` at the given setting.

The images of the individual basis vectors witness `CentralNormalization`.
For any such normalization, the two label maps agree with its Jordan
translations on unipotent labels. Indeed the parts coincide and evaluating
on every test gives identical basis vectors in that block. Injectivity of
the basis identifies the indices. Thus `Realizes.covariance` applies the
recursive covariance theorem to a solution of the coefficient system and
obtains `CoefficientFamilies.ShiftCovariance`. This says that
$a_{\mathrm{ell}}$, $a^{\mathcal E}_{\mathrm{ell}}$ and, in the quasi-split
case, $b_{\mathrm{ell}}$ are unchanged by the Jordan translations on the
respective extended elliptic unipotent sets. The compatibility assumptions
on the ordinary input and the auxiliary image maps remain essential to
this derivation.

## From semisimple classes to Jordan translations

For an extension $q$ with kernel the given auxiliary torus,
`Descent.BoundedOrigins` asks that each admissible ordinary label of the
extended elliptic range central in the quotient have a semisimple class
containing the localization of a bounded rational central element $t$.
Here boundedness means bounded outside $S$.

Multiplication by the inverse of the chosen representative of $[t]$ carries
this point into the image of the auxiliary torus, by the definition of the
kernel of the bounded quotient. The resulting part is unipotent. Applying
`ΓEell_preimage` now gives a Jordan presentation of the original label.
For an extended endoscopic label the coordinate vector of its basis element
in the ordinary basis is nonzero. Any index in its support lies in the
same part, belongs to the extended elliptic range, and inherits admissibility
and centrality. Applying the ordinary argument to this index supplies the
part needed by `ΔEell_preimage`. There is no separate bounded representative
hypothesis on the endoscopic labels.

## The two laws

`ShiftCovariance.descent` also takes `CentralSources`, proper transfer
matching, and `EllipticInputs`. The reverse implications for elliptic
membership follow from `CentralEllipticPreimages`. The bounded origin
argument makes Proposition 2.1 applicable whenever there is no Jordan
presentation. For the central case the forward implications justify the
empty product formulas at the translated labels. Ordinary elliptic support
identifies the indicator-weighted expressions with $a_{\mathrm{ell}}$ even
off the ordinary elliptic set. Covariance then identifies both the difference
and the extended residual with the corresponding empty products at the
unipotent labels. No finite place in $S$ is required.

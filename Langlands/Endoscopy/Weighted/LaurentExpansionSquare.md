# A Laurent expansion on the disc and puncture

For ring maps $A\to E$ and $B\to F$ into fields, a `DiscSquare` consists
of isomorphisms $\operatorname{Spec} A\simeq\operatorname{Spec} B$ and
$\operatorname{Spec} E\simeq\operatorname{Spec} F$ commuting with the two
structure maps. `overPuncture` regards the second isomorphism as one over
$\operatorname{Spec} B$ and `trans` pastes two such squares.

Suppose $L,E$ are valued fields and a ring isomorphism $e:L\simeq E$
satisfies $e(z)\in\mathcal O_E$ if and only if $z\in\mathcal O_L$.
The assumption uses the images of the two algebra maps to the fields.
These are the underlying sets of the integer rings. Thus `onIntegers`
restricts $e$ and its inverse, and `integerSquare` applies the spectrum
functor to this restriction and to $e$. Commutativity follows from the
formula for the restriction on underlying elements.

For $E=\Omega((t))$ with $\Omega$ any field, `seriesSquare` uses
`LocalField.Laurent.powerSeriesEquivIntegers` on the disc and the identity
on the puncture. Its square commutes because the integer corresponding to
a power series maps to that series in the Laurent field. This is the
generic-point calculation for `laurentDiscIso` in `LaurentPicardProof`.
Pasting with `integerSquare` gives `expansionSquare` from the power series
disc to the integer disc of $L$. Its puncture map is exactly the spectrum
of $e$, as recorded in `expansionSquare_puncture`. The preservation of
integers is the part of `CompletedLoops.exists_expansion` needed for this
construction in the completed unramified case.

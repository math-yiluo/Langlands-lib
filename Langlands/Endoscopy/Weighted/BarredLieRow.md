# The ordinary Lie input at a barred Levi

In Waldspurger, *À propos du lemme fondamental pondéré tordu*,
§6.2 (p. 158), the inner sum in \(I\) is the endoscopic side of
the standard Lie identity of §3.6 (p. 139) for a barred Levi.
`BarredLieRow` packages a specialization of `StandardDiagram.Realization`
for this step. The diagram uses the ambient datum of the placed
induction \(P\), two actions and two Levi root sets. Its realization
supplies the ordinary and induced `LieUnitFamily` data with their
measures. A single `RegularParameter` \(b\) supplies the ordinary
argument by projection and every stable argument by restriction.
The induced terms use the full stable subtraction.

`AllRegular` requires the ordinary weighted identity at every regular
parameter of this realization. It has the center-index normalization
of Halleck-Dubé, Definition 16.5 and (16.1.1), p. 152. The extension
to all regular parameters is an explicit hypothesis here. For the
convention in which the ordinary class character is evaluated at the
inverse dual point, `lifts` enumerates the lifts of `D.inverse`.
`datum` identifies the ambient datum of the corresponding tower node
with that at the original lift. The two index hypotheses specify the
normalization of the `StandardDiagram`.

`index` composes inversion on elliptic lifts with this enumeration.
`coefficient` uses `EndoscopicLifts.coefficient_invertElliptic` to get
\[
    i(q)=I_M I_G(\operatorname{index}(q))^{-1}.
\]
`weighted_eq` applies the input at \(b\), changes variables by `index`,
distributes \(I_M\) and substitutes the computed coefficient. Thus
the ordinary weighted value equals the exact inner sum used by
`barredDescentSum`, with `stable` evaluated at the reindexed nodes.
This change of variables concerns the right side of the Lie identity.
Identifying the realized character, integral data, actions, root sets
and the argument with those of a geometric descent remains a separate
condition on the application.

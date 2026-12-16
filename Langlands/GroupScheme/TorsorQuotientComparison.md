# Scheme and sheaf quotient fibres

For a group scheme \(G/S\) acting on \(Z/S\), `QuotientObject.toSheaf`
is the fully faithful functor from the quotient fibre of scheme torsors
to that of fppf sheaf torsors. This is an internal comparison between
`TorsorQuotient` and `PresheafTorsor.Quotient` over a fixed base.

`sheafTorsor` equips the point presheaf of a scheme torsor \(P\) with
the sheaf property, the simply transitive point action, and local
nonemptiness. For every \(T/S\), the projection \(P\times_S T\to T\)
generates an fppf covering sieve contained in the section sieve because
the other projection is a point of \(P\) on this cover.

The functor sends the map to \(Z\) and the arrows of torsors to their
natural transformations on points. Faithfulness follows by Yoneda.
For fullness, recover the torsor arrow from the equivariant natural
isomorphism by `pointsMapEquiv`. Its compatibility with the map to
\(Z\) follows by faithfulness of `schemeYoneda`.

`essImage_toSheaf_iff` characterizes the essential image. The underlying
presheaf must be representable by some \(X/S\) with flat, locally finitely
presented and surjective structure map. Necessity follows by transport of
the representation along the given isomorphism. Conversely, use
`PresheafTorsor.Action.realize` on this representation and recover the
map \(X\to Z\) by fullness of `schemeYoneda`. The formula for the
realized action gives equivariance of this map and makes the representing
isomorphism an arrow in the quotient fibre.

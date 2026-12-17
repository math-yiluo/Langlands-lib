# A nonempty open of smooth cameral parameters

Ngô, *Le lemme fondamental pour les algèbres de Lie*, §4.7, pp. 64–66,
defines the open $\mathcal A^\diamondsuit$ by transversality to the
discriminant. Proposition 4.7.1 gives nonemptiness under $\deg D>2g$ and
Lemma 4.7.3 characterizes the open by smoothness of the cameral curve.
`SmoothCameralNonemptyStatement` states the resulting existence assertion
directly on a parameter scheme. It does not assert the transversality
criterion itself.

Work over an algebraically closed field, on a smooth proper geometrically
connected curve with a line bundle of degree greater than twice the genus.
The toral quotient comes from a reduced root datum on finite free lattices,
a base satisfying `GoodCharacteristic`, an étale torsor under a finite
group acting by root datum automorphisms, and compatible dilation actions.
The hypothesis `HasSplitPresentation D (E.twistedBase D)` specifies the
positive weighted coefficient presentation used for interpolation. Take
any locally noetherian scheme `B` representing the presheaf of sections of
that base. These are explicit inputs to this geometric statement.

The conclusion includes finiteness of `E.twistedCover D`, used in forming
`smoothCameralOpen`. It asserts that two opens of `B` have a common point.
The first is the image on `B` of the part of the universal section above
the regular semisimple open. The second removes the image of the complement
of the smooth locus of the universal cameral projection. Thus smoothness
is imposed along an entire fiber. The point here is a scheme point of `B`.
The statement makes no rationality claim over a finite field.

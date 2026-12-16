# Schemes of sections under change of base

Ngô Bảo Châu, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS 111
(2010), §4.2.3, pp. 57–58, uses the functor of sections of the twisted
Chevalley scheme and §4.5, p. 60, evaluates the universal section. The
source is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.
The comparison here is a formal consequence of that functorial description.

Suppose $X'$ over $B'$ is the pullback of $X$ over $B$, with projections
$q:X'\to X$ and $b:B'\to B$ in the cartesian square. Let $C$ be a scheme
over $X$. Given a scheme $S'$ over $B'$, regard it also as a scheme over
$B$ by composition. The canonical identification
$S'\times_{B'}X'\simeq S'\times_B X$ followed by the pullback adjunction
for $q$ takes each section with values in $C$ to one with values in $q^*C$.
`changeParameter` is this operation on sections. `sectionBaseChangeIso`
assembles it into a natural isomorphism using
`weilRestrictionBaseChangePresheafIso` and `schemeYonedaBaseChangeIso`.

If $A$ represents the functor on $B$, `changeRepresentation` gives a
representation on $B'$ by $b^*A$ using `representedBaseChangeIso`.
`evaluation_changeRepresentation` identifies the new universal section
by applying naturality to the projection $b^*A\to A$.
`classify_changeParameter` states that the new classifying map is adjoint
to the old one. Its proof cancels the forward and inverse maps of the
presheaf comparison. These formulas hold without flatness assumptions on
$b$. Existence of the original representing scheme is a separate hypothesis.

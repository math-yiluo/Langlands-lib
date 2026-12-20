# Geometry of the toral bundle at a mark

Ngô, *Le lemme fondamental pour les algèbres de Lie* (2010), §5.3,
pp. 93–94, uses evaluation at infinity to construct the pointed base. The
proof of Lemma 5.3.2 uses the vector space structure of the toral fibre and
the regular semisimple locus of the Chevalley fibre.

`ToralSpacePresentationStatement` isolates two geometric facts underlying
that argument. Let a reduced root datum with a base be given over a field
satisfying `GoodCharacteristic`. Take a toral twist on a scheme $S$ over
this field with compatible dilation and suppose its finite group torsor
has a section over a finite étale surjection $P\to S$. For each line bundle
$D$ on $S$ the statement asserts both of the following.

* `E.twistedSpace D` admits `HasSplitPresentation D`. This means a linear
  presentation by finitely many locally free coefficients of fixed ranks
  which split on a finite étale cover, tensored with positive powers of $D$.
* The regular open `E.twistedRegular D` in `E.twistedBase D` maps
  surjectively to $S$. Each fibre meets this open. No rational point in
  each fibre is required.

This is a derived formulation on the whole scheme. In a torsor frame the
Cartan space carries a linear action with scalar weight one, giving the
coefficient bundle by descent. In frames of both twists, regularity is the
nonvanishing of the discriminant, which is nonzero in good characteristic.
The degree bound in Lemma 5.3.2 enters the separate evaluation argument.

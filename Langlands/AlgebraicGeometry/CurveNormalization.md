# Individual normalizations of reduced curves

`Langlands.AlgebraicGeometry.IsCurveNormalization ξ` is a predicate on
`ξ : Z ⟶ Y`. The morphism is finite, every local ring of `Z` is an integrally
closed domain, and there is a dense open `U` of `Y` over which `ξ` is an
isomorphism with `ξ⁻¹(U)` dense in `Z`. The second density condition rules
out extra components lying entirely over the complement. Neither curve has
to be connected. Scheme normality is `AlgebraicGeometry.IsNormal` from
`StacksFrontier.AlgebraicGeometry.Properties.Normal`.

`CurveNormalizationStatement` states three consequences for any Noetherian
reduced target, including a reduced curve of finite type over a field.

* The predicate is equivalent to finiteness, normality of the source and
  birationality in the sense of `AlgebraicGeometry.IsBirational`. This last
  condition is bijectivity on the generic points of components together
  with isomorphisms on their local rings.
* Given a normalization and a morphism `f : T ⟶ Y` from a normal scheme
  taking every generic point of a component to a generic point of a component,
  there is a unique lift `T ⟶ Z` of `f`.
* Two such normalizations are uniquely isomorphic over `Y`.

These are characterization and uniqueness statements. They neither assert
existence of a finite normalization for every Noetherian scheme nor require
an arbitrary normal scheme mapping to `Y` to lift without the condition on
generic points.

## Origin

Ngô, *Le lemme fondamental pour les algèbres de Lie*, Publ. Math. IHÉS **111**
(2010), printed p. 68 before Corollary 4.8.1, pp. 90–91, §5.1, and p. 92,
§5.2 before Proposition 5.2.1, uses normalizations of individual cameral and
spectral curves and their uniqueness at geometric points. The retained
edition is `ngo-2010-fundamental-lemma-published`, SHA-256
`63ca68fc7eb1cc3797faeec044869838da310248be7332c47a1fd19ffc809309`.

The statement isolates the normalization facts behind that usage. For
Noetherian reduced targets one may pass from the open description to the
generic points component by component. In the other direction a finite
birational morphism is closed and admits an isomorphism over a dense open.
The identification with the normalization scheme and the lifting property
are the ones in `StacksFrontier.AlgebraicGeometry.Morphisms.Normalization.Components`
and `StacksFrontier.AlgebraicGeometry.NormalizationBaseChange.UniversalProperty`.
Applying the lifting property in both directions gives the unique isomorphism.
This file states the comparison and gives no proof.

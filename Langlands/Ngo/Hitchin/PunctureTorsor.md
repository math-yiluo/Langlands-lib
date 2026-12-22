# Torus torsors on a geometric punctured disc

`punctureSection` chooses a section of each fppf torsor under a torus over
$k((t))$ for an algebraically closed field $k$. This local ingredient for
the geometric gluing of Ngô, *Le lemme fondamental pour les algèbres de Lie*,
§4.15, p. 84, is derived from the norm criterion and descent. The choices
are individual and no naturality in families is asserted.

1. `torusTorsor_section` works over any field satisfying `HasDimensionLEOne`,
   the finite separable norm criterion. The torus is affine and smooth. The
   shear isomorphism of the torsor gives the same two properties by descent.
   Surjectivity gives nonemptiness, so `exists_finiteGalois_point_of_smooth`
   produces a point over a finite Galois extension. The difference of its two
   pullbacks gives `torsorCocycle`. By `IsTorus.cocycle_isTrivial_of_dimensionLEOne`
   this cocycle is trivial on that cover. The spectrum map of the field extension
   is an effective epimorphism. `exists_section_of_isTrivial` therefore descends
   the point corrected by a trivializing cochain to a section over the field.
2. `laurentDimensionLEOne` uses the surjective Laurent valuation. Its ring of
   integers is isomorphic to the power series ring. Via this isomorphism it is
   a finite local algebra over a Henselian local ring, hence Henselian. Its
   residue field is identified with $k$ by the constant coefficient map.
   `henselianDiscreteDimensionLEOne` now gives the required norm condition.
3. Applying the first result over this field and choosing a section gives
   `punctureSection` for an arbitrary torus, including a nonsplit one.

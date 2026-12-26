# Smooth space presentations of framed torsors over a field

`SmoothEtaleAtlas F` consists of a scheme smooth over the base and an étale
surjection from its functor of points to $F$, together with the condition
that the diagonal of $F$ is representable by immersions. The atlas map
itself must be representable, étale and surjective on scheme tests. There
is no quasi-compactness hypothesis.

Suppose the base is the spectrum of a field and $F$ is an étale sheaf
whose underlying presheaf is isomorphic to that of a presheaf of
commutative groups. Then `SmoothEtaleAtlas.representable` produces a
smooth separated representing scheme in the sense of an existence theorem.

* Transport the immersion and atlas to the underlying presheaf of the
  group, written additively. Its diagonal is closed by
  `GroupIdentity.isClosedImmersion_diag_of_etale_field_atlas`, since the
  smooth atlas scheme is locally of finite type. Transport closedness back.
* Apply `etaleAtlasFppfSheaf` to obtain fppf descent. The diagonal and
  atlas make the sheaf an algebraic space. The field theorem
  `separatedAddCommGroupSheafSchemeRepresentability` now gives a separated
  representing scheme locally of finite type.
* The atlas gives an étale surjection of schemes onto this scheme.
  Smoothness over the field descends along that surjection.

For the framed torsors of an affine flat locally finitely presented
commutative coefficient group, `RigidifiedRepresentation.ofSpace` applies
this argument to `rigidifiedGroups` and uses `ofScheme` to give the
presentation with its contracted product. `ofSpace_separated` records
separatedness. The hypotheses are an atlas as above, the étale sheaf
condition for the framed classes, and injectivity of marked evaluation
on every test. This is a field case reduction for Ngô, *Le lemme
fondamental pour les algèbres de Lie* (2010), §4.5.6 and Proposition
4.5.7, pp. 62–63. It does not construct the atlas or assert the same
scheme representability criterion over an arbitrary parameter base.

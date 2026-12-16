# An absolute Galois lift of the rotation

`Langlands.LocalField.TameLaurent.ambientGenerator` proves `AmbientGeneratorStatement`.
For a finite intermediate field in the given separable closure, `coordinates`
constructs the tame parameter and `generator` produces its rotation by the
specified primitive root, proving that the intermediate extension is Galois.
Both this field and the separable closure are therefore normal over the base.
Surjectivity of `AlgEquiv.restrictNormalHom` gives a lift of the rotation.
The formula for restriction to an intermediate field proves agreement on
every element under its inclusion. This argument chooses a lift for a single
finite subextension and makes no claim of compatibility among choices.

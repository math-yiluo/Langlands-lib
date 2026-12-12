# Affine models of regular local centralizers

`RegularFibreInnerFormModelsOfDivisionStatement` gives a common quasi-split
model up to étale inner form for the ordinary and twisted centralizers in the
local matching fibre of a regular rational Harris similitude. It assumes
division of the rational algebra and uses the unramified extension of the test
datum. The ordinary fibre consists of points geometrically conjugate to the
diagonal rational point, and the twisted fibre consists of points whose ordered
norm is geometrically conjugate to it.

`regularFibreInnerFormModels_of_division` realizes every model by the same
base change of the rational centralizer torus to \(\mathbb Q_p\).
The descent construction in `HarrisKottwitzRegularNormCentralizer` gives an
involutive algebra map over the coefficient field by geometric conjugation.
For an ordinary point the coefficient field is \(\mathbb Q_p\) and the image
is the commutant of that point. For a twisted point the field is the
unramified extension \(L\) and the image is the commutant of the ordered norm.

Over an affine test algebra \(R\), scalar extension preserves the commutant
by flatness over the coefficient field. It also preserves the involution
and commutes with maps of test algebras. For the twisted model, the extended
algebra map intertwines coefficient Frobenius with Frobenius followed by
conjugation by the twisted point. The iterated-norm identity forces a twisted
centralizer point over \(L\otimes_{\mathbb Q_p}R\) to commute with the norm.
Its unique preimage among the rational centralizer similitudes is
Frobenius-fixed, so the fixed-coefficient calculation descends it to the
points over \(\mathbb Q_p\otimes_{\mathbb Q_p}R\).

The affine point comparison for base change identifies these natural
equivalences with the affine points of the base-changed torus. A torus is a
connected reductive group and is its own Borel, so the models use the
reflexive étale inner-form witness.

This construction supplies the local centralizer models used in the regular
orbital terms in Kottwitz, *On the λ-adic representations associated to some
simple Shimura varieties*, Inventiones Mathematicae **108** (1992), equations
(5.1)–(5.2). It derives the affine models from geometric norm matching and
the rational centralizer torus calculation.

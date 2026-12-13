# Cyclic descent for the norm resolution over fields

The field version of Hilbert 90 extends to a reduced Artinian coefficient algebra. The proof uses `residueTensorEquiv` to separate the residue fields. The determinant norm and the generator commute with each projection, so the solutions given by `cyclicTensorHilbert90_field` assemble to a unit solving the original equation.

For any field extension of the ground field, a finite separable algebra obtained by extending a finite separable field is reduced and Artinian. Applying this observation to both centralizer fields gives `resolutionDescent_field` by the ambient and fixed unit descent lemmas. This supplies the field case of the cyclic descent used to compare localized twisted Gram coordinates.

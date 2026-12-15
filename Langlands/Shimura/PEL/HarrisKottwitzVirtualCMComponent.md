# Frobenius on the geometric CM component

`WittQuadratic.generatorAction` acts on the integral Dieudonné module of the geometric fibre of a `VirtualCMModel`. It uses the image of the chosen integral element through the imaginary quadratic field, the centre and the CM field of the model. `pull_generator` identifies its scalar extension with rational pullback by the geometric field action. This follows from compatibility of that field action with the integral order and `VirtualDieudonne.pull_ofHom`.

The action commutes with Frobenius and satisfies `QuadraticOperator` for the two labeled Witt roots, by applying the ring map to the quadratic equation. Suppose the model residue field acts through the embedding induced by the Witt comparison. Given bases indexed by the same finite type on the component at the first root and its Frobenius preimage, `cmComponent_order` gives a nonzero Frobenius determinant of Witt order

$$\sum_{\tau:E\to\mathbb R} \operatorname{cmMultiplicity}(T.\Phi,\Phi(\tau)),$$

where the first argument is the model CM type and the second is the Harris section. This specializes `crystalOrder_determinant` using `geometric_character`. The source root is specified by its Frobenius image, allowing both the split and inert cases of the imaginary quadratic field.

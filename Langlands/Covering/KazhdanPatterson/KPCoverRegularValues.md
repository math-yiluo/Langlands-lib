# Character values over the regular semisimple locus

`HasCoverRegularValues` asks for a complex character value at every lift of a regular semisimple matrix, for each irreducible admissible representation. The value in `HasCharacterValue` works for every Haar measure. `coverRegularValues` proves this for a locally split central cocycle with coefficients in the roots of unity of order dividing $n$, given that $n$ is nonzero in the local field and the coefficient group has exponent dividing $n$.

This is the regular case of the character descent in Li, *La formule des traces pour les revêtements de groupes réductifs connexes II*, §4.3. The proof derives it from `coverReducedLocalValue` by checking two properties of the matrix centralizer in `regularSemisimple_fixedAlgebra`.

* A separable characteristic polynomial gives a squarefree annihilator by Cayley–Hamilton. The associated endomorphism is semisimple, hence so is conjugation on endomorphisms. Transport across the matrix algebra equivalence gives semisimplicity of the adjoint action.
* The cyclic basis for the matrix forces any two elements of the fixed algebra to commute. Thus the product of a nilpotent element with any fixed element is nilpotent. Its left multiplication has zero trace. Nondegeneracy of the fixed trace pairing forces the nilpotent element to vanish.

The trivial modular character makes the chosen Haar measure right invariant. Applying the reduced case with a cover exponential chart gives a constant density on a neighborhood for this measure. Second countability and `isCharacterDensityOn_of_oneHaar` extend the identity to all Haar measures. Local constancy then gives the claimed value.

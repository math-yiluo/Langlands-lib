# Norm pullback of leading-block characters

The determinant of multiplication in a finite étale algebra is the product of the field norms in its component coordinates. For an unramified field extension of degree \(d\), the valuation of a norm is \(d\) times the valuation upstairs. The theorem `UnramifiedEtaleCoordinates.Cycle.character_etaleNorm` combines these facts to express the pullback of an unramified character of parameter \(z\) as the product of component characters of parameter \(z^d\).

On a diagonal linear block, the ordered cyclic norm is diagonal with entries equal to the corresponding étale norms after extension of scalars. Taking determinants of the singleton blocks identifies these entries with the arguments of the unramified characters. This proves `linearBlockCharacter_eq_of_orderedNorm` in the Borel coordinates of `SimilitudeLeviLinearSatake`. A diagonal element of the base integral level has integral entries in both the matrix and its inverse. Each singleton determinant is therefore a unit in the valuation ring, so its unramified character is trivial.

The torus norm equation for unitary similitudes becomes a matrix equation after applying `matrixUnit`. The compatibility of the block coordinates with base change and ordered norms yields `leviBlocks_torusNorm` by taking the blocks of this equation.

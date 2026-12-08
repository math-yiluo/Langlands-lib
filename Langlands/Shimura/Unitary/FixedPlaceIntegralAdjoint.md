# An integral Hermitian matrix for a fixed-place adjoint

At an unramified fixed place of a CM field, let \(\rho\) be an involution of the completed matrix algebra that induces CM conjugation on scalars and preserves the standard integral matrix order. The definition `fixedPlaceIntegralGram` chooses an invertible integral Hermitian matrix defining \(\rho\).

The field-level Hermitian adjoint theorem supplies a Hermitian matrix \(H\) over the completed field. Since \(\rho\) preserves the matrix order, each \(H^{-1}E_{ij}H\) is integral, where \(E_{ij}\) is a matrix unit. Choose an entry of \(H\) with greatest valuation in the multiplicative convention. Lift that value to a scalar \(a\) from the totally real completion using ramification index one. Then \(a^{-1}H\) is integral by the choice of entry, and \(aH^{-1}\) is integral by evaluating the conjugated matrix units in its column. Conjugation fixes \(a\), so the scaled matrix remains Hermitian and has the same adjoint.

The integral Gram matrix gives unit normalization in this order. The proof transfers the self-adjointness equation to the valuation ring, applies the integral adjoint normalization, and maps the congruence equation back to the completed field.

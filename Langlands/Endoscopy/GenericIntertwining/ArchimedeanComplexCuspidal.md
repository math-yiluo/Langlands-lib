# Cuspidal parabolics of the complex bilinear models

`FormLie.isMinimal_of_complex` applies the Cartan argument from
`ComplexCuspidalMinimal` to a monomial form with trivial field involution.
Multiplying the matrix by \(i\) multiplies each infinitesimal form equation
in `FormLie.mem` by \(i\), so it preserves the Lie algebra. The dagger is
conjugate transpose and thus anticommutes with multiplication by \(i\).

`even_isMinimal_of_isCuspidal` takes `specialLie` for the split even form.
Its field involution is the identity by construction.

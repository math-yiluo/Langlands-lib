# Finite Dieudonné duality compatible with Cartier evaluation

`CoherentDual` specifies an equivalence between the module of a finite
Cartier dual and the linear dual with values in the Witt fraction field
modulo the Witt ring. Its operator and naturality equations are the ones
in `FiniteDieudonneRealization.CompatibleWithDual`. It additionally
requires compatibility with evaluation into the bidual. The geometric
bidual map is characterized here by its pairing on arbitrary test schemes.
The linear comparison on the dual group must carry this map to the usual
evaluation of functionals. This is an extra hypothesis on the comparison.

`CoherentDual.skew` gives the application to a morphism $a:G\to G^D$
whose transpose under Cartier evaluation is $-a$. Naturality transfers
$a$ across the pairing. Bidual compatibility then replaces evaluation on
the dual by evaluation on the original scheme. The resulting composite
is pullback by the transpose of $a$, so additivity gives the minus sign.
The conclusion is skew symmetry, which does not require cancelling two
in a torsion module.

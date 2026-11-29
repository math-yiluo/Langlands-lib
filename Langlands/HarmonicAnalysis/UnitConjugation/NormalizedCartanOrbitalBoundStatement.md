# Boundedness of discriminant-normalized Cartan orbital integrals

`NormalizedCartanOrbitalBoundStatement` states the fixed-Cartan bound in Harish-Chandra, *Harmonic Analysis on Reductive p-adic Groups*, Part VI §1, Theorem 13, printed pp. 63–64. It specializes the reductive group to the unit group of a finite-dimensional semisimple algebra over a characteristic-zero nonarchimedean local field. The field and the algebra have independent universes.

For a regular base point `x`, the algebra centralizer `C` is its Cartan subalgebra. The `hC` argument is a proof of its commutativity used to define the common orbit map `cartanOrbitalPoint`. Each regular `y : C` has the same stabilizer as `x`. A fixed compatible measure `ν` on the left coset space by that stabilizer is used for every `y`. Inversion identifies these left cosets with the right cosets used in the source formula.

For every Schwartz–Bruhat test `f`, the bound holds over the entire regular part of the fixed Cartan, including points approaching its singular locus. The factor `Real.sqrt (LinearHaarScaling.Internal.absE (adjointEta F y)).toReal` is the square root of the normalized local absolute value of the distinguished adjoint coefficient. This absolute value is the scaling factor of additive Haar measure, as required by the source normalization. The module states the bound.

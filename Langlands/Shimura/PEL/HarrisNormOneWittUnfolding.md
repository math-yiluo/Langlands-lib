# Unipotent change of variables for Witt orbital integrals

Let \(p\) be the regular normalized point in the Witt Levi given by `HarrisWittLeviRepresentative`. The map `harrisNormOneWittUnipotentInclusion` includes the parabolic radical \(N\) in the signed norm-one group. It is a closed embedding because the radical is closed in the norm-one parabolic and the parabolic inclusion is a closed embedding.

The Lang map \(L_p(n)=p^{-1}n^{-1}pn\) pushes the chosen radical Haar measure to a positive multiple of itself by `map_harrisRealUnipotentDisplacement`. Regular semisimplicity gives the required injectivity of adjoint displacement. For each parabolic element \(m\), conjugation \(A_m(n)=m n m^{-1}\) is a topological group automorphism of \(N\) and
\[
L_{m^{-1}pm}=A_m^{-1}\circ L_p\circ A_m.
\]
Haar uniqueness gives a scalar for the pushforward by \(A_m\). Functoriality of pushforward gives the inverse scaling for \(A_m^{-1}\), so the two scalings cancel. Thus `exists_pos_map_harrisRealUnipotentDisplacement_conj` gives a common Lang map scalar throughout the parabolic conjugacy class.

The Iwasawa quotient map uses the representatives \(m n k\). Their conjugate of \(p\) is \(k^{-1}(m^{-1}pm)L_{m^{-1}pm}(n)k\). The definition `harrisNormOneWittConstantTermCoordinates` drops the Lang map from this expression and evaluates \(k^{-1}(m^{-1}pm)n k\). The measurable change of variables on the product fixes \(m,k\) and applies the Lang map on \(n\), whose Haar scaling is the common positive scalar above. Combining the product change of variables with the quotient Haar formula yields `exists_pos_map_harrisNormOneWittConstantTermCoordinates`, an equality for the image of the supplied orbital measure under the conjugacy map.

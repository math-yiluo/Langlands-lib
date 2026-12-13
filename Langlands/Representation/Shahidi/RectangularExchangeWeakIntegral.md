# Evaluation of the exchanged weak intertwining integral

After the extra upper radical acts through the Whittaker character, the pivot kernel consists of the first coefficient at \(g^{-1}\), the second coefficient at its remaining block argument, and the complementary determinant power \(|\det g|^{c/2-s}\).

`rectangularExchange_testedIntegral` fixes the target column block and integrates the tested value of the actual weak intertwining integral in the square target coordinate. The proof removes the singular pivots using vanishing of the source section, transfers joint integrability through the determinant density and affine change of variables, and uses the weak integral identity after a measure-preserving regrouping of the three variables. It gives the product of the pivot integral, the source cutoff Fourier value and the first central character at minus one.

The pivot integrability hypothesis is stated separately from the pointwise weak integral. This is the fixed-column calculation underlying Shahidi, *Fourier transforms of intertwining operators and Plancherel measures for GL(n)* (1984), Proposition 4.5, for excess \(c=1\).

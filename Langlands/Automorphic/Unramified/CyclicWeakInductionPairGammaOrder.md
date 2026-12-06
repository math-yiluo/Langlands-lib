# Local gamma orders for pairs of cuspidal cyclic weak inductions

`CyclicWeakInductionPairGammaOrderStatement` concerns two actual cuspidal weak
inductions along the same cyclic extension of number fields. The two ranks
are independent. It uses irreducible admissible local components of supplied
cuspidal presentations for the lower pair, the first upper source and the
Galois conjugates of the second upper source. At each lower finite place and
complex spectral parameter the order of the local gamma function is the sum
of the orders of the upper gamma functions over the places above that place
and over the conjugates counted by their Galois indices.

The proof uses cuspidal contragredients to form the two sides' untwisted and
determinant-twisted factor families. Weak induction is preserved by passing to
contragredients. The forward and contragredient Euler matching at almost all
places follows from `weakInductionOrbitPairEulerValues`, using
`weakInductionOrbitBaseChange`. The completed cuspidal pair functional equation
supplies the input for every determinant twist to `normTwistedPairGammaOrder`.
The resulting comparison applies at any finite place, including the ramified
places of the cyclic extension.

This is the gamma-order consequence of the global argument in Henniart–Herb,
*Automorphic Induction for GL(n) (over Local Nonarchimedean Fields)* (1995),
§§8.14–8.16, printed pp. 180–184. Retained source ID
`henniart-herb-1995-induction`, SHA-256
`5e753525048b08007d9605baa9019c8e792512887305ec2e39ae9c3bee6a963e`.

# Vogan character data

`VoganCartan` starts with a θ-stable Cartan Lie algebra of a linear real reductive group. It supplies commutativity in the ambient real algebra. Its subgroup is the centralizer of the Cartan Lie algebra in the full group. The factors are the intersection with the maximal compact subgroup and the exponential of the intersection of the Cartan Lie algebra with the real −1 eigenspace of θ.

`cartanWeightSpace` uses the adjoint bracket against the complex Cartan. A coroot is the bracket of vectors in opposite root spaces, normalized to have root value 2. A root is imaginary if it vanishes on the split part and compact imaginary if, in addition, its space lies in the complexified compact Lie algebra. These are the roots of the compact Cartan in the centralizer of the split factor and its compact Lie algebra, respectively.

`VoganCharacterData` requires `R.IsConnectedRealPoints`. The group realizes the full real hull and the identity component is polynomially dense in that hull. The data give the Cartan factorization, a continuous complex character of the Cartan subgroup, and the complex-linear weight λ̄. Regularity requires the evaluation of λ̄ on each imaginary coroot to be real and nonzero. Positive imaginary roots are selected by positive coroot evaluation. The half-sums ρₘ and ρₘ∩ₖ use, respectively, all these positive roots and the compact ones among them. The finite root set bounds both sums. On the real Cartan the differential of Γ is specified by evaluating Γ on exponentials, with weight λ̄ + ρₘ − 2ρₘ∩ₖ.

## Source

David A. Vogan, Jr., *Representations of Real Reductive Lie Groups*, Birkhäuser, 1981. Definition 6.6.1, printed pp. 409–410, gives the character data, positivity and differential. The root-space and coroot formulas express the usual roots and normalized coroots of the complexified Cartan in adjoint Lie algebra terms.

The Library source is `vogan-1981-representations-real-reductive` at SHA-256 `32dd344b307e26f05e45707df8470a223e9791da4ce1c76f0c26f829c447f55f`.

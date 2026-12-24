# Split degrees and the complexified nilradical

For a parabolic pair with split part equal to the split part of the chosen
Cartan, `splitPositive` consists of the Cartan roots positive on the regular
split element of the pair. `complexNilradical_eq` expresses the complexified
nilradical as the sum of their root spaces.

The setting is the comparison of induction procedures in D. Vogan,
*Representations of Real Reductive Lie Groups* (1981), Definition 6.6.11
and Lemma 6.6.12, printed pp. 418–419, and Theorem 6.6.15, pp. 420–421.
The common split part allows the same regular element to be used in the
ambient group and in a theta-stable Levi. Positivity here concerns roots on
that element. Definition 6.6.13 on p. 419 concerns the sign of the exponent
for the refining parabolic.

The eigenspace arguments for general compatible pairs are internal.
`ParabolicPair.mem_complexNilradical_of_lie_eq_smul` in `JacquetModuleSplitCartan`
puts a complex eigenvector with positive real eigenvalue in the complex
nilradical, by specialization of its positive-real-part hypothesis.
Conversely the real
nilradical is spanned by positive eigenvectors, so one can test containment
of its complexification on such vectors. The identity `split_lie` evaluates
the adjoint action on each root space. Grouping the weight spaces by this
eigenvalue gives the desired sum, with zero weight contributing nothing.

For an injective complex Lie homomorphism preserving the regular element,
`map_complexNilradical_eq` computes the image when the whole range is a sum
of Cartan weight spaces. The image lies both in the range and in the ambient
nilradical. For the reverse inclusion, each vector of a positive root space
in the range lifts to an eigenvector with the same eigenvalue by injectivity.

# Recovering the sign on the split plane within one family

Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6,
Lemma 7.6.2, pp. 135–136 compare the component characters using the
Jacquet calculation with two extra copies of the GL block. Here the GL
length is one and the replacement base is empty. The block multiset alone
cannot distinguish the degree-zero parameters for $O_0$ and $SO_1$.
`MixedPlane.FamilyMarked` uses `MixedSelect.FamilyInput`, which only asks
for identification of the inducing fiber within a family closed under
full derivatives. The enlarged chains also use standard modules on such
a family. Coverage at the enlarged parameter is required for occurrences
with a nonzero induction coefficient.

`FamilyMarked.Enlargement` expresses the part of the enlargement calculation
needed at the marked ambient dual. It requires a chain with the same Weil
label, endpoints and multiplicity in case (c). Given the even rule it must
have vanishing full derivative, and the even predecessor followed by ascent
must give the enlarged base with the prescribed generator value.

`FamilyMarked.same` assumes this calculation, `MixedTailFamilyStatement`,
self-duality on the original parameter, a family selection, a negative
embedding, and the split family with its diagonal and normalizations.
The ambient Jacquet criterion and the supplied derivative realizations give
the even rule and bound the Jacquet word by a factorial multiple of the
induction at the resulting tempered label. The embedding gives a nonzero
coefficient by `jacquetWord`, hence also a nonzero induction coefficient.
Coverage places the corresponding class in the standard module. Temperance
of all factors other than the non-tempered quotient and distinctness of the
quotients identify the occurrence. `TableOcc.gen_of_label` then reads the
sign at the erased coordinate.

For the remaining fields of `MixedPlane.Same`, duality identifies the
selected inducing quotient. The empty base removes the old generator
conditions and the upper neighbor test. Length one puts the added block
below the chain and makes the lower derivative chain empty. These facts
give the required `MixedShift.Data`.

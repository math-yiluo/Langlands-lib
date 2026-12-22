# Reading the sign of the inner plane from the enlarged Jacquet word

This is the length-one, empty-base case of the character comparison in
Atobe–Gan–Ichino–Kaletha–Mínguez–Shin, arXiv:2410.13504v3, §7.6,
Lemma 7.6.2, pp. 135–136. The added length is below the bottom of the
chain. The proof uses the Jacquet calculation after adding both copies
of the GL block.

`MixedPlane.Marked` assumes an empty replacement base and GL Arthur length
one. It compares the dualities and the residual quotient with the selection
table. On the original ambient group it requires the Jacquet setup and its
inputs. On the inner packet it gives a tempered fiber, the erased coordinate
with the GL label, and coverage of the factors of the enlarged standard
modules. The enlarged chains with the same numerical data must admit the
indicated realizations of the even derivative and ascent.

`Marked.same` constructs `MixedPlane.Same` in case (c). Its hypotheses
include `MixedTailStatement` and `MixedEnlargementStatement`, fixed Weil
labels, a selected inducing occurrence, an ambient negative embedding,
and the split family with its diagonal and operator normalizations.
The ambient Jacquet laws and derivative criterion let the enlargement
calculation produce a tempered label $τ$ with the enlarged parameter and
the same generator value as the marked ambient dual. The tail bound
controls the Jacquet word by a factorial multiple of the standard
induction at $τ$. By `jacquetWord` the embedding makes the coefficient
at the dual of the marked smaller constituent nonzero. The corresponding
coefficient of the standard induction must then be nonzero as well.

The selection identifies the inducing quotient. Its tempered base has no
blocks, so the restriction and shift conditions on old generators are
vacuous, as is the upper neighbor test. Length one excludes the coincident
endpoint and makes the lower derivative chain have zero steps. This gives
all the fields of `MixedShift.Data`. Finally, whenever an inner occurrence
gives the ambient quotient, coverage puts its non-tempered class in a
standard module at $τ$. All other factors are tempered. Distinct heads
therefore identify the occurrence with the one at $τ$. Reading the erased
coordinate by `TableOcc.gen_of_label` gives the required sign.

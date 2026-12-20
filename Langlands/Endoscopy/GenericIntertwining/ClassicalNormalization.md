# From the Arthur scalar to the classical Whittaker equations

AGIKMS (arXiv:2410.13504v3), §§1.7–1.8 and 2.1–2.3, relates the
operator $R=r^{-1}J$ to the local coefficient through the regularity and
value of $Cr$. The results here concern one complex line. They combine the
factor decomposition of `ArthurLine` with the signed product in
`ClassicalLine` and the operator comparisons in `ClassicalApplication` and
`ExceptionalApplication`.

`ClassicalTable.ArthurReduction` records the partition and factor products
for an `ArthurLine` and comparisons with the maximal steps in the signed
table. For each step a common unit may occur in the Weyl and epsilon
factors. `scalar` proves that the original scalar equals the product of
normalizers in a punctured neighborhood of zero. `scalar_ne` proves its
nonvanishing there. With the exact inversion list and stability of values
at one, `extends_one` gives an analytic extension at zero of the product of
the ordered coefficient and the original scalar. The signed pair and
single products both cancel, giving value one.

`rescale` uses punctured nonvanishing to convert the normalization defining
$R$ to the equality needed for the continued comparison. `whittaker` applies
this to the ordinary equation. In `exceptional`, the parameter for the
original representative may be given by a separate `ArthurLine`. The
hypotheses transport the root fields up to permutation, $L(0)$, $L(1)$
and $\epsilon(0)$ to the residual data. `scalar_congr` then identifies
the scalars, and the conclusion on the original source uses $L(\epsilon)$
with the translated operator and target functional.

These statements require the indicated factor and chamber comparisons,
line evaluations, inversion enumeration and stability. They supply neither
the local Langlands factor identities nor existence of the line families.

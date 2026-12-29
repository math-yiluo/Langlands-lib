# A reduction of Kottwitz sign reciprocity to finite places

`kottwitzSignHilbertReduction` proves `KottwitzSignHilbertReductionStatement`.
It assumes `KottwitzRankSignHilbertStatement`, the comparison of the rank
sign with the relative Hilbert sign at one finite place. All real-place
comparisons and the global product calculation are included in the proof.

Choose one global quasi-split inner model $Q$ for the given connected
reductive group $G$. Choose Killing diagonals $a,b$ for $Q,G$ respectively.
At each place the chosen local model is isomorphic to the localization of
$Q$ by `QuasiSplitInnerForm.nonempty_iso_model_fieldExtension`. By
`IsKillingDiagonal.baseChange` and `IsKillingDiagonal.of_iso`, the images
of $a,b$ are therefore valid diagonals for the local comparison.

At a finite place apply the hypothesis to these diagonals. At a real
place `kottwitzRealSign_eq_relative` first identifies the Killing index
of $G$ read over the completion with that of the localized group. Both
indices in the exponent now count the positive entries in the corresponding
diagonals. The isomorphism of the real completion with $\mathbb R$ restricts
to the given embedding. `KottwitzHilbert.real_relative` computes the sign
from these counts.

The local signs now agree everywhere with the relative Hilbert signs of
the single pair $a,b$. `KottwitzHilbert.product` supplies both the finite
support assertion and the product formula by quadratic Hilbert reciprocity.

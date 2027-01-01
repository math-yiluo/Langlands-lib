# Arithmetic and Weil Verdier duality

For an arithmetic complex $K$, `dualRealization` gives the existence of
an isomorphism
$$
R_X(D_X^{\mathrm{arith}}K)\simeq D_X^{\mathrm{Weil}}(R_X K).
$$
It makes no naturality assertion as $K$ varies.

The tensor comparison `realizationTensorRight` supplies the pairing
hypothesis of `dualRealizationOfImage`. The remaining essential image
hypothesis follows from `dualImage`, by induction on support.
Thus the arithmetic object representing the pairing realizes the
Weil dual. The comparison allows a lower weight estimate to be
expressed using an upper estimate on an arithmetic dual.

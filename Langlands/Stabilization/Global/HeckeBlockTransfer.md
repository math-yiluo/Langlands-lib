# Finite-place transfer for products and proper Levi terms

`HeckeBlockTransferStatement` gives a finite-place calculation for the
proper terms of Arthur, *The endoscopic classification of representations*,
§3.4, pp. 149–151, (3.4.8)–(3.4.10), and Mok, *Endoscopic classification
of representations of quasi-split unitary groups*, arXiv:1206.0882v5,
§4.3, pp. 94–96, (4.3.11)–(4.3.21). It uses the unramified shifts in
the display preceding Arthur (1.4.1), p. 27. The conclusion concerns
the finite-place part of [lower-degree induction](HeckeInduction.md).

## Two descriptions of a polynomial family

Write \(p(v,w)\) for a polynomial at a place \(w\) of \(K\) above a finite
place \(v\) of \(F\). The conditions below are required for all \(w\)
over almost every \(v\).

* `Represents P c p` uses one representative \(a\) of the global class
  \(c\). For every lift of the Frobenius class of \(a\), the characteristic
  polynomial of the standard summand of the appropriate Frobenius power
  is \(p(v,w)\). The power is the inertia degree at \(w\).
* `Describes P s p` uses a formal sum \(s\) of arbitrary degree. Its
  cuspidal labels must be unramified and `P.poly s` must equal \(p\).
  Addition of formal sums multiplies these polynomial families.

Given the first condition, the same \(a\) works in
[`P.Fits a s`](HeckeSpectralImage.md) for **every** sum of ambient
degree satisfying the second condition. In the other direction,
if a parameter gives \(c\), transfer its finite description to \(a\)
by `Fits.congr` and evaluate the two formulas on the same lift.
Its block sum then describes \(p\). The exceptional places can depend
on the parameter.

## Twists, duals and assembly

For a lower label \(L\), `Twist P L` starts with a polynomial family
representing \(L.c\) in its own parameter system. It specifies nonzero
scalars \(z(v,w)\) and assumes the effect of \(L.\tau\) on individual
unramified cuspidal labels. They remain unramified and their polynomial
roots scale by \(z(v,w)\). For each Arthur shift the other scalar is
\((\mathrm Nw)^{-e}\). `scale_shift` uses
`AuxiliaryTransfer.charpoly_smul_eq_scaleRoots` and commutation of the
two scalings. Scaling roots respects multiplication. Taking the product
over the shifts and then the multiset of blocks gives `Twist.summand`
for every transported parameter of the lower label. Only finitely many
cuspidal classes occur in any such calculation.

`Exchange P` specifies a norm-preserving permutation of places over
each \(v\). It assumes that the unshifted matrix of the dual label is
conjugate to the inverse transpose at the exchanged place, with
unramifiedness preserved. This includes conjugate duality. The reversal
of the exponents and the normalized reciprocal polynomial in
[HeckeDualBlocks](HeckeDualBlocks.md) give the formula for a whole
block. Multiplication then gives `E.opposite p` for the dual of any sum
describing \(p\).

For a product, take the product of the two twisted lower families.
For a Levi term, take \(p\) for the GL part and multiply by its
exchanged reciprocal, then by the twisted residual family when present.
In each case the given degree identity and `Represents` for that
product yield the common representative in `Fits`. The residual case
allows every transported parameter of its lower label.

The classification programme supplies the GL block description and
cuspidal localization rules in applications. The standard embeddings of
the endoscopy programme and normalized induction in the trace formula
programme must supply the polynomial formulas on the ambient Frobenius
classes. The result is conditional on these inputs and makes no
assertion that a particular lower label occurs.

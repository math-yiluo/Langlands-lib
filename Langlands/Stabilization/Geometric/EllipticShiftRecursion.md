# Shifts in the elliptic coefficient recursion

The central case of Jordan decomposition in Arthur, *A stable trace
formula I*, (1.3), and the proof of Lemma 2.1 in *A stable trace formula
III*, pp. 16–18, motivate the following calculation with the recursion of
I, §7. Corollary 2.2(b) of *A stable trace formula II* states (2.9) for
stable elliptic labels. The calculation here gives a sufficient condition
for a translation identity on the **entire** extended elliptic basis,
including the complement used when testing on unstable functions.

## Assumptions and conclusion

`CoefficientSystem.EllipticShifts` specifies a collection of self-transports
of the two distribution bases at each setting. These are the equivalences
of `Descent.BasisTransport`, including compatibility with evaluation and
stable nullity. Each shift must preserve the input invariant elliptic
coefficients. For each proper representative it must admit a shift on the
auxiliary group preserving admissibility of stable labels in both directions.
The image map must intertwine this shift and the original shift, including
when the image is zero. The existence of these shifts is an input. The
calculation applies to arbitrary such transports, with no assumption on a
particular central representative or the presence of finite places.

For any solution of the coefficient system, `EllipticShifts.covariance`
proves invariance of the invariant and endoscopic elliptic coefficients
and, in the quasi-split case, of every residual elliptic coefficient.

## Proof

`BasisTransport.ProperPairs` records a permutation of pairs preserving
the image rule, the rational weight and the lower elliptic coefficient.
The product of this permutation with the permutation of extended labels
restricts to an equivalence of the fibres at corresponding parts. Hence
the two lower coefficient vectors have corresponding finite supports.
Reindexing by the fibre equivalence transports the proper sum, retaining
all preimages of each label. The invariant block transports by the ordinary
coefficient assumption. Subtracting transports the residual vector and
taking extended coordinates gives `residual_shift`. Adding the residual
back precisely in the quasi-split case and taking ordinary coordinates
gives `endoscopic_shift`.

`compatible_pairs` constructs the permutation by well-founded induction
on the coefficient recursion rank. Keep each proper representative fixed
and act on its stable labels by the chosen lower shift. This preserves the
weight. The image rule is the transfer hypothesis. For the coefficient,
the solution equation uses a lower residual coordinate on admissible
indices and zero otherwise. The induction hypothesis supplies the lower
permutation, so `residual_shift` on that smaller problem and preservation
of admissibility give equality in both cases. This argument precedes any
vanishing assertion on the complement of the stable basis.

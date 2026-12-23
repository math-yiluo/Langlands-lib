# Reflection on a split middle plane

This calculation derives the parameter restriction for the split residual
orthogonal group of dimension two in the induction conventions of AGIKMS
(arXiv:2410.13504v3, §§1.2–1.3 and §1.7). The ambient dimension is
$2m+2$ with $m$ arbitrary, including zero. Work over a real or complex
field with the split antidiagonal form and monotone self-dual labels
having exactly two zeros.

`middlePlane` uses monotonicity and duality to identify the zero axes
with the middle coordinates $a,b$. By the split Lie algebra criterion,
`middleDirection` is a split vector $Z$ with diagonal entries $1,-1$ on
these axes and zero elsewhere. In particular it is nonzero.

`middle_split` computes the split map of `stableTransport` as

$$X \longmapsto X-2\operatorname{Re}(X_{aa})Z.$$

Indeed, the split matrices are diagonal since reversal has no fixed axis.
Multiplication by the middle transposition on opposite sides permutes
the two diagonal entries. The infinitesimal isometry equation makes the
entries negatives of each other, and self-adjointness makes them real.
The displayed formula follows entry by entry.

`middle_split_neg` specializes to $Z$. Evaluating a fixed parameter at
this vector forces it to vanish there. Conversely, the formula shows that
any parameter vanishing there is fixed (`middle_parameter_iff`). This
condition applies to parameters required to be invariant under reflection.
An individual character from a pair of exchanged constituents may be
transported to a different character.

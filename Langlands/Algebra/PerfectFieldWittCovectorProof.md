# The fraction quotient description of Witt covectors

`Langlands.WittCovector.perfectFieldCovector` proves
`PerfectFieldCovectorStatement` for every perfect field \(k\) of characteristic
\(p>0\). Write \(W=W(k)\), \(L=\operatorname{Frac}(W)\), and
\(q:L\to L/W\). The proof constructs the comparison from truncated vectors
using the direct limit in `EventuallyZeroWittCovector`.

## Descent and bijectivity

At length \(n+1\) consider the two \(W\)-linear maps from \(W\)
\[
 s_n(x)=\operatorname{trunc}_{n+1}(\sigma^{-n}x),\qquad
 b_n(x)=q(x/p^{n+1}).
\]
Here \(s_n\) is `stageScalar` viewed as a linear map for the twisted action.
It is surjective because truncation is surjective and Frobenius is invertible.
The kernel of truncation is characterized by vanishing of the first \(n+1\)
coefficients. By `WittVector.mem_span_p_pow_iff_le_coeff_eq_zero`, this is
divisibility by \(p^{n+1}\), which the twist preserves in both directions.
Clearing denominators gives the same kernel for \(b_n\). Thus
`LinearMap.liftOfSurjective` gives a well-defined stage map with value
\(b_n(x)\) on \(s_n(x)\).

The transition sends the unit to \(s_{n+1}(p)\) because Witt Verschiebung
sends \(1\) to \(p\) in characteristic \(p\) on the base. By linearity it
sends \(s_n(x)\) to \(s_{n+1}(xp)\), and cancelling \(p\) gives
\(b_{n+1}(xp)=b_n(x)\). Induction gives compatibility with every transition.
`DirectLimit.Module.lift` assembles these maps into a linear comparison \(e\).
Every covector comes from a stage, so equality of the two kernels at each
stage gives injectivity.

For surjectivity, write a representative as \(y=a/b\) with \(b\ne0\).
`WittVector.exists_eq_pow_p_mul'` gives \(b=p^n u\) with \(u\) a unit. Thus
\(y=(au^{-1}p)/p^{n+1}\), even when \(b\) is a unit. This realizes \(q(y)\)
at a stage of positive length, including length one when \(n=0\).

## Operators on any representative

Suppose \(e(z)=q(y)\). Express this particular \(y\) as \(x/p^{n+1}\) as above.
Injectivity identifies \(z\) with the image of \(s_n(x)\). Frobenius fixes the
stage unit and is semilinear, so it sends that image to the image of
\(s_n(\sigma x)\). Fraction Frobenius extends Witt Frobenius and fixes \(p\),
which gives \(e(Fz)=q(\sigma y)\).

Take \(w\) with \(e(w)=q(\sigma^{-1}y)\). The Frobenius formula and injectivity
give \(Fw=z\). The identity `verschiebung_frobenius` now gives
\(Vz=pw\), hence \(e(Vz)=q(p\sigma^{-1}y)\). Both formulas therefore hold
independently of the chosen representative.

The normalization is that of [Fontaine, *Groupes p-divisibles sur les corps
locaux*](https://numdam.org/item/AST_1977__47-48__1_0/), Astérisque 47–48
(1977), Chapter II, nos. 1.3–1.4 (printed pp. 73–74), 2.1 (p. 79), 2.2
(pp. 81–82) and 2.3 (p. 83), with the final division by \(p\) of no. 2.3.

# Signs of the two rational classes in a local elliptic trace fibre

`Langlands.Endoscopy.EllipticSL2.LocalStatement` asks for the local form of
[the determinant parametrization](Conjugacy.md). The fields are
nonarchimedean local fields of characteristic zero and the real field.
They are in `Type` to use `Langlands.LocalClassField.normSign` and the
nonarchimedean Hilbert symbol. Write $d$ for a nonsquare in $F$,
$E=F(\eta)$ with $\eta^2=d$, $N=N_{E/F}(E^\times)$ and $\kappa$ for
`normSign E`, the complex function equal to $1$ on $N$ and $-1$ elsewhere.

## Coordinates and assertion

`LocalClasses d` requires a multiplicative equivalence
$F^\times/N\simeq\mathbb Z^\times$ whose values on representatives,
cast to $\mathbb C$, equal $\kappa$. Take $z=a+b\eta$ of norm one with
$b\ne0$. Write $\gamma=M_d(z)$ in the [matrix convention](Matrix.md).
The function `classSign z` on $\mathrm{SL}_2(F)$ evaluates $\kappa$ on
$\delta_{01}/b$ using zero-based indices. It returns zero if the ratio is
zero. The proposition rules out that case on the trace fibre of $\gamma$.
For each $g\in\mathrm{GL}_2(F)$ with $\delta=g\gamma g^{-1}$ it requires

$$
 \frac{\delta_{01}}{b}\det(g)=g_{00}^2-dg_{01}^2,\qquad
 \operatorname{classSign}_z(\delta)=\kappa(\det g).
$$

The first formula comes from the upper-right entry of the product with
the adjugate. Its right side is the norm of $g_{00}+g_{01}\eta$, nonzero
because the first row is nonzero. Inverting the determinant does not
change a quadratic character. Thus the formula also explains the use of
this sign with the inverse conjugation convention in orbital integrals.

Equality of the signs must characterize rational conjugacy on the trace
fibre. For $t\in F^\times$, `scaled z t` is the determinant-one matrix
with diagonal entries $a$, upper-right entry $tb$ and lower-left entry
$dt^{-1}b$. This is conjugation by $\operatorname{diag}(t,1)$. The Lean
definition checks the determinant by cancelling $tt^{-1}$. The statement
requires this representative to have the same trace and sign $\kappa(t)$.
For every $t$ outside $N$, every element of the fibre must be conjugate
to exactly one of $\gamma$ and `scaled z t`. The sign of $\gamma^{-1}$
relative to $\gamma$ must be $\kappa(-1)$.

`LocalStatement` requires `LocalClasses` in both settings. In the
nonarchimedean case it identifies $\kappa(t)$ with the complex value of
`LocalClassField.hilbertSymbol F` at $(d,t)$. In the real case it identifies
it with the ordinary sign of $t$. It also requires a real norm-one point
with $d=-1$, $a=0$ and $b=1$ whose matrix is not rationally conjugate to
its inverse. The assertions about classes, characters and the example are
statements here. The local index calculation for nonarchimedean fields is
available in [QuadraticNormIndex](../../ClassFieldTheory/Local/QuadraticNormIndex.md).

## Sources and conventions

T. Kaletha, *Lectures on the Stable Trace Formula with Emphasis on SL₂*,
§2.2, pp. 52–54, especially (2.2.1) and the determinant exact sequence
on p. 53 (`singapore-endoscopy-beyond-2024`, PDF pp. 65–67, SHA-256
`4ecb5b7137ac4cb5ed7d544e3801c69232653837252c2787a475e8cf70096951`).
The local index sentence is read with domain $E^\times$ for the norm,
as in the exact sequence immediately above it.

J.-P. Labesse and R. P. Langlands, *L-indistinguishability for SL(2)*,
§2, pp. 729–731 (`labesse-langlands-1979-l-indistinguishability-sl2`,
PDF pp. 4–6, SHA-256
`fa8caeff1c665eda645902d9c60c682347b141700a73d5f033c5fd0bb956745c`),
use the determinant character and compute off-diagonal entries using the
ordered basis $(1,\tau)$. With $\tau=\eta$, reversing this basis gives the
matrix used here. The ratio formula and the real rotation test are derived
specializations. The statement concerns rational classes and does not
assert a normalization of the absolute transfer factor.
